"""Standalone F4 matrix-cost estimator.

Run python3 f4_estimate.py n0 [s0 [q [omega]]].
Omitted arguments default to s0=n0, q=256 and omega=2.81.
Run without arguments to show this help.
Use --list-paper for paper case IDs, or --check-paper [ID ...] to verify them.
Default searches depend only on the field and dimensions, not named schemes.
The default applies even-characteristic Thomae-Wolf reduction where applicable,
then compares Square, Hybrid and Shared-trace F4 on the resulting square core.
Hashimoto reductions (including auxiliary solves) are opt-in.
Use --partition to price an explicitly specified block configuration.
--check-paper reproduces the main application-table results at omega=2.81;
default searches do not consult the parameter catalogue.
Lower and Upper use the same route and guesses with different column-width
bounds. Lower is not a lower bound on attack complexity. Costs cover F4 matrix
work; linear reduction setup is excluded. Only the standard library is required.
"""

import argparse
from bisect import bisect_left
from functools import lru_cache
from itertools import accumulate
from math import comb, expm1, inf, isfinite, isqrt, log2
from typing import NamedTuple


# Hilbert profiles and logarithmic arithmetic (models/support_costs.py).


def N(n, d):
    if d < 0:
        return 0
    if n == 0:
        return int(d == 0)
    return comb(n + d - 1, d)


@lru_cache(None)
def profile_family(s):
    """All prefix profiles in O(s^2) integer operations.

    Removing one variable multiplies the series by (1-z). Its first
    nonpositive difference occurs no later than the previous cutoff, so
    taking positive truncation after every difference preserves the result.
    """
    assert s >= 0
    family = [None] * (s + 1)
    current = tuple(comb(s, d) for d in range(s + 1))
    family[s] = current
    for n in range(s-1, -1, -1):
        differences = []
        previous = 0
        for value in current:
            difference = value - previous
            if difference <= 0:
                break
            differences.append(difference)
            previous = value
        current = tuple(differences)
        family[n] = current
    return tuple(family)


@lru_cache(None)
def profile(n, s):
    assert s >= n >= 0
    return profile_family(s)[n]


def lg(x):
    return log2(x) if x else -inf


def logsum(values):
    values = [v for v in values if v != -inf]
    if not values:
        return -inf
    peak = max(values)
    return peak + log2(sum(2**(v - peak) for v in values))


# Standard monomials in ascending grevlex order (models/seed_bounds.py).


@lru_cache(None)
def H(n, s, d):
    h = profile(n, s)
    return h[d] if 0 <= d < len(h) else 0


def layer(n, s, d, t):
    return min(H(n, s, t), H(n, s, d)) - min(H(n, s, t-1), H(n, s, d))


@lru_cache(None)
def standard(n, s, d, j):
    """j-th standard monomial in ascending grevlex, one based."""
    assert 1 <= j <= H(n, s, d)
    if n == 0:
        assert d == 0 and j == 1
        return ()
    lo, hi = 0, d
    while lo < hi:
        mid = (lo + hi) // 2
        if H(n, s, mid) >= j:
            hi = mid
        else:
            lo = mid + 1
    t = lo
    before = min(H(n, s, t-1), H(n, s, d))
    assert j - before <= layer(n, s, d, t)
    return standard(n-1, s, t, j-before) + (d-t,)


def standards_below(n, s, d, mon):
    if not H(n, s, d):
        return 0
    if n == 0:
        return 1
    t = d - mon[-1]
    before = min(H(n, s, t-1), H(n, s, d))
    return before + min(layer(n, s, d, t), standards_below(n-1, s, t, mon[:-1]))


@lru_cache(None)
def largest_seed(n,s,d):
    e=d-1
    # Under the assumed Lefschetz-chain/MS model, generators with largest
    # variable x_i exist precisely when H_{e-1,i} > H_{e,i}. Their largest
    # member is x_i times the largest standard monomial of degree e-1.
    # The smallest such i gives the largest seed in grevlex: every later
    # candidate has positive exponent in a strictly later variable.
    for i in range(2,n+1):
        h=H(i,s,e-1)
        if h>H(i,s,e):
            v=list(standard(i,s,e-1,h))
            v[-1]+=1
            v[0]+=1
            return tuple(v)+(0,)*(n-i)
    return None


# Prefix bounds and pair counts (affine/table8_prefix_weight.py).


def prefix_counts(r, s, last_degree):
    heights = [1] + [0] * last_degree
    for j in range(1, r):
        limit = len(profile(j, s)) + 1
        heights = [v if p <= limit else 0
                   for p, v in enumerate(accumulate(heights))]
    return list(accumulate(heights))


def prefix_limit(r, s, d, b):
    if r == s:
        weight = 2*d if d <= r//2 + 2 else r + 3
        return min(b, weight - int(b < d) - b)
    # In the s-variable square staircase the last residual variable is
    # an interior prefix. At positive offset its exponent is >= tau-1.
    E = len(profile(r - 1, s)) - 1
    if r <= 2 or b <= E + 2:
        return b
    h = profile(r, s)
    crossing = bisect_left(h, h[b - 2], 0, E + 1)
    assert crossing <= E
    return min(b, crossing + 3)


def pair_row_budgets(r, s, e):
    original = 2 * (r - 1) * min(r * H(r, s, e - 1), N(r, e) - H(r, s, e))
    candidates = 0
    for j in range(2, r + 1):
        h = profile(j, s)
        if e <= len(h):
            generators = max(0, h[e-1] - (h[e] if e < len(h) else 0))
            candidates += (j - 1) * generators
    assert 2*candidates <= original
    return original, 2*candidates


# Affine column bounds after degree completion (affine/affine_round_bounds.py).


class LayerBounds:
    """Encode exponent vectors additively, largest variable index most significant.

    Within a fixed degree the smallest code is the largest grevlex monomial.
    No digit carries occur in products of total degree at most maximum.
    """
    def __init__(self, r, s):
        self.r, self.s = r, s
        self.regularity = len(profile(r, s))
        self.maximum = self.regularity + 1
        self.bits = self.maximum.bit_length()
        self.units = [1 << (i*self.bits) for i in range(r)]
        self.tau = [self.encode(standard(r, s, h, H(r, s, h)))
                    for h in range(self.regularity)]
        self.prefix_tables = {}
        self.quotient_bounds = {}
        self.old = {}
        for e in range(2, self.regularity + 1):
            for j in range(r, 0, -1):
                surviving = H(j, s, e)
                if H(j, s, e-1) > surviving:
                    v = standard(j, s, e-1, surviving + 1)
                    self.old[e] = self.encode(v) + self.units[j-1]
                    break

    def encode(self, monomial):
        return sum(u*a for u, a in zip(self.units, monomial))

    def standard_quotient(self, n, e):
        # Largest q such that q*x_r^e is standard in degree n.
        key = n, e
        if key not in self.quotient_bounds:
            count = min(H(self.r, self.s, n), H(self.r, self.s, n-e))
            self.quotient_bounds[key] = (self.encode(standard(self.r, self.s, n-e, count))
                                         if count else None)
        return self.quotient_bounds[key]

    def ceiling(self, degree, threshold):
        """Least code of this degree at least threshold, or None."""
        if threshold <= degree:
            return degree
        if threshold > degree*self.units[-1]:
            return None
        # Match as many high digits as possible. A first strict increase
        # leaves the remaining degree in x_1 for the smallest possible code.
        mask = (1 << self.bits) - 1
        prefix, remaining, successor = 0, degree, None
        # Higher zero digits cannot improve the successor beyond the first
        # zero digit above the threshold. Keep that digit for a possible carry.
        highest = (threshold.bit_length() - 1) // self.bits
        for unit in reversed(self.units[1:min(self.r, highest + 2)]):
            digit = (threshold // unit) & mask
            if digit < remaining:
                successor = prefix + (digit+1)*unit + remaining-digit-1
            if digit > remaining:
                return successor
            prefix += digit*unit
            remaining -= digit
        candidate = prefix + remaining
        return candidate if candidate >= threshold else successor

    def segments(self, d, new_pairs):
        """Lower bounds on the codes in each layer of this post-completion round.

        New halves at a seed get their own cofactor bound. Every subsequent
        use of a new reducer has a J-standard source under earliest reduction.
        """
        old_seed = largest_seed(self.r, self.s, d) if not new_pairs else None
        if new_pairs:
            if d-1 >= len(self.tau):
                return [None]*(d+1)
            top = 1 + self.tau[d-1]
        elif old_seed is not None:
            top = self.encode(old_seed)
        else:
            return [None]*(d+1)
        bounds = [None]*d + [top]
        for n in range(d, 0, -1):
            source = bounds[n]
            if source is None:
                continue
            for e in range(1, min(n, self.regularity)+1):
                a = n-e
                candidates = []
                if e in self.old:
                    candidates.append(source - self.old[e])
                if e < self.regularity:
                    ordinary = self.standard_quotient(n, e)
                    if ordinary is not None:
                        candidates.append(max(ordinary, source-e*self.units[-1]))
                    if new_pairs and n == d and a:
                        witness = self.standard_quotient(d-1, e)
                        if witness is not None:
                            candidates.append(max(1+witness, source-e*self.units[-1]))
                if not candidates:
                    continue
                q = self.ceiling(a, min(candidates))
                if q is None:
                    continue
                for h in range(min(e, len(self.tau))):
                    b, target = a+h, q+self.tau[h]
                    if bounds[b] is None or target < bounds[b]:
                        bounds[b] = target
        return bounds

    def prefix_slices(self, new_pairs):
        # F_j(a) is the maximum first-j degree of a standard monomial of
        # degree a. The extremal test replaces its prefix by x_j's and its
        # suffix by x_r's, using strong stability of the complement.
        if new_pairs in self.prefix_tables:
            return self.prefix_tables[new_pairs]
        limit = self.maximum
        h = profile(self.r, self.s)
        counts = [[1] + [0]*b for b in range(limit+1)]  # one DP per total degree
        tables = [[(1,)*(b+1)] for b in range(limit+1)]
        caps = [[] for b in range(limit+1)]
        for j in range(1, self.r):
            last = len(profile(j, self.s))-1
            ranks = [sum(H(i, self.s, p-1) for i in range(j+1, self.r+1))
                     for p in range(last+1)]
            assert ranks == sorted(ranks)
            prefixes = [min(a, bisect_left(ranks, size)-1) for a, size in enumerate(h)]
            double = [max((prefixes[a]+prefixes[b-a]
                           for a in range(max(0, b-len(h)+1), min(b+1, len(h)))), default=-1)
                      for b in range(limit+1)]
            for b in range(limit+1):
                cap = min(b, max(last + (1 if new_pairs else 2), double[b],
                                 1+double[b-1] if new_pairs and b else 0))
                caps[b].append(cap)
                counts[b] = [v if t <= cap else 0
                             for t, v in enumerate(accumulate(counts[b]))]
                tables[b].append(tuple(accumulate(counts[b])))
        self.prefix_tables[new_pairs] = list(zip(tables, caps))
        return self.prefix_tables[new_pairs]

    def layer_counts(self, d, new_pairs):
        """Count each layer after completion, allowing all live columns as reducers."""
        slices = self.prefix_slices(new_pairs)
        mask = (1 << self.bits) - 1
        result = []
        for b, endpoint in enumerate(self.segments(d, new_pairs)):
            if endpoint is None:
                result.append((0, 0))
                continue
            tables, caps = slices[b]
            remaining, width = b, 0
            exponents = tuple((endpoint // u) & mask for u in self.units)
            for i in range(self.r-1, 0, -1):
                remaining -= exponents[i]
                if remaining:
                    width += tables[i][remaining-1]
                if remaining > caps[i-1]:
                    break
            else:
                width += 1
            result.append((width, width))
        return result


def matrix_prices(c, reducers, n, residual, rank, length, omega):
    # Same Schur complement, priced with dense or sparse triangular updates.
    if not n:
        return (lg(0), lg(0))
    z = max(1, min(n, residual, rank))
    schur = lg(residual) + lg(n) + (omega-2)*lg(z)
    dense = (lg(c) + lg(reducers) + lg(n) - (3-omega)*lg(min(n, reducers))
             if reducers else lg(0))
    sparse = lg(length) + lg(reducers + n + reducers*n)
    return logsum((dense, schur)), logsum((sparse, schur))


# Reducer supports and elimination costs (affine/affine_reducer_mass.py).


class ReducerMass:
    def __init__(self, r, s):
        h = profile(r, s)
        self.regularity = len(h)
        self.standard = [sum(h[:b+1]) for b in range(len(h)+2)]
        self.generators = [0] * len(self.standard)
        self.types = [[] for _ in self.standard]
        for e in range(2, self.regularity+1):
            for j in range(r, 0, -1):
                count = max(0, H(j, s, e-1) - H(j, s, e))
                if count:
                    self.generators[e] += count
                    # Heads with smaller maximum variable precede this head.
                    length = self.standard[e] + self.generators[e]
                    for b in range(e, len(self.standard)):
                        copies = count * N(r-j+1, b-e)
                        self.types[b].append((length, copies, e))
        for b, types in enumerate(self.types):
            types.sort(reverse=True)
            assert sum(n for _, n, _ in types) == N(r, b) - H(r, s, b)

    def layer(self, b, slots, max_old_degree, extra_standard):
        """Fill the available reducer positions in decreasing order of length."""
        types = self.types[b]
        if extra_standard:
            types = sorted([*types, (self.standard[b], extra_standard, 0)], reverse=True)
        total = 0
        for length, copies, e in types:
            if e <= max_old_degree:
                used = min(slots, copies)
                total += used * length
                slots -= used
                if not slots:
                    break
        return total

    def row_length(self, d):
        return max(self.standard[e] + self.generators[e] for e in range(d+1))


def batch_prices(c, reducers, n, residual, rank, length, mass, omega, assembly, updates, prices):
    """Prices per dense/assembly unit and per explicit coefficient update."""
    dense, _ = matrix_prices(c, reducers, n, residual, rank, length, omega)
    mul, update = prices
    schur = lg(residual) + lg(n) + (omega-2)*lg(max(1, min(n, residual, rank)))
    sparse_tri = mul * assembly + update * updates
    return dense + lg(mul), logsum((lg(sparse_tri), schur + lg(mul)))


def matrix_options(c, reducers, n, residual, rank, length, mass, omega, *, prices=(1, 2)):
    return batch_prices(c, reducers, n, residual, rank, length, mass, omega,
                        mass + n * length, n * mass, prices)


def return_cost(c, rows_per_witness, witnesses, residual, length, mass, omega, *, details=False, prices=(1, 2)):
    # Maximise the per-row bound over a batch, then sum the witness budgets.
    first = rows_per_witness
    total = first * witnesses
    knee = max(first, min(total, max(1, residual)))
    sizes = (first, knee, total)
    options = [matrix_options(c, c, n, residual, residual, length, mass, omega, prices=prices)
               for n in sizes]
    dense, sparse = (max(option[i]-lg(n) for option, n in zip(options, sizes))
                     for i in (0, 1))
    price = lg(total) + min(dense, sparse)
    if details:
        # At every sparse batch size the update count per work row is mass.
        return price, total * mass if sparse < dense else 0
    return price


def prefix_batch(r, s, d, mass, prefixes, rank):
    """Bound a batch opening with only homogeneous leading heads."""
    columns = [prefixes[prefix_limit(r, s, d, b)] for b in range(d+1)]
    unavailable = [H(r, s, b) for b in range(d+1)]
    unavailable[-1] += mass.generators[d]
    residual = sum(unavailable)
    width = sum(columns)
    weight = sum(mass.layer(b, c-u, d-1, 0)
                 for b, (c, u) in enumerate(zip(columns, unavailable)))
    pairs = pair_row_budgets(r, s, d-1)[1] // 2
    return (width, width-residual, pairs, residual, residual if rank is None else rank,
            mass.row_length(d), weight)


def completion_budgets(r, s, mass):
    """Yield the terminal envelope, then one returning envelope at a time."""
    layers = LayerBounds(r, s)
    regularity = mass.regularity
    degrees = [(regularity+1, False)] + [(d, True) for d in range(1, regularity+1)]
    for d, new_pairs in degrees:
        counts = layers.layer_counts(d, new_pairs)
        weight = sum(mass.layer(b, columns, regularity, H(r, s, b))
                     for b, (columns, _) in enumerate(counts))
        yield d, sum(c for c, _ in counts), weight


def round_budgets(r, s):
    if s > N(r, 2):
        raise ValueError("the table assumes independent quadratic input pivots")
    mass = ReducerMass(r, s)
    regularity = mass.regularity
    completed = completion_budgets(r, s, mass) if r < s else None
    prefixes = prefix_counts(r, s, regularity+1)

    phases, returns = [], []
    for d in range(3, regularity+2):
        if r == s or d <= regularity:
            rank = mass.generators[d] if r == s or d < regularity else None
            row = prefix_batch(r, s, d, mass, prefixes, rank)
        else:
            _, width, weight = next(completed)
            length = mass.row_length(d)
            pairs = pair_row_budgets(r, s, d-1)[1] // 2
            residual = mass.standard[d]
            row = (width, width, pairs, residual, residual, length, weight)
        assert row[6] <= row[1] * row[5]
        phases.append(row)
    if completed is not None:
        for d, width, weight in completed:
            length = mass.row_length(d)
            assert weight <= width * length
            returns.append((width, H(r, s, d-1), mass.standard[d], length, weight))
    return phases, returns


# Refined degree and cofactor bounds (affine/table7_refined.py).


def entering_limits(j, s):
    """Allowed preceding prefix degree at each height through D_j+2."""
    row = profile(j, s)
    previous = len(profile(j - 1, s)) - 1
    crossing = [previous] + [
        bisect_left(row, value, 0, previous + 1) for value in row[previous + 1:]
    ]
    limits = list(range(len(row) + 2))
    if j >= 3:
        for offset in range(1, len(crossing)):
            witness = len(crossing) >= 3 and any(
                3 + crossing[offset] - earlier in (0, 1)
                for earlier in crossing[:offset])
            height = previous + 2 + offset
            limits[height] = min(height, crossing[offset] + 2 + int(witness))
    return limits


def interior_prefix_counts(r, s, maximum):
    counts = [1]
    for j in range(1, r):
        partial = list(accumulate(counts))
        counts = [partial[min(cap, len(partial) - 1)]
                  for cap in entering_limits(j, s)[:maximum + 1]]
    return list(accumulate(counts + [0] * (maximum + 1 - len(counts))))


@lru_cache(maxsize=2)
def reducer_classes(r, s):
    hilbert = profile(r, s)
    classes = []
    for e in range(2, len(hilbert) + 1):
        length = sum(hilbert[:e + 1])
        for j in range(r, 0, -1):
            heads = max(0, H(j, s, e - 1) - H(j, s, e))
            if heads:
                length += heads
                classes.append((length, heads, e, j))
    return sorted(classes, reverse=True)


def refined_batch(r, s, d, mass, prefixes, rank):
    columns, reducers, pairs, residual, rank, length, old_mass = prefix_batch(
        r, s, d, mass, prefixes, rank
    )
    total = 0
    for b in range(d + 1):
        cap = prefix_limit(r, s, d, b)
        slots = prefixes[cap] - H(r, s, b)
        if b == d:
            slots -= mass.generators[d]
        assert slots >= 0
        for row_length, heads, e, j in reducer_classes(r, s):
            if not slots:
                break
            if e > b or e >= d:
                continue
            # A head with maxvar j < r already occupies e prefix factors.
            # For j == r the only cofactor of this degree is a power of x_r.
            copies = 1
            if j < r:
                available = min(b - e, cap - e)
                copies = comb(r - j + available, r - j) if available >= 0 else 0
            used = min(slots, copies * heads)
            total += used * row_length
            slots -= used
    assert total <= old_mass
    return columns, reducers, pairs, residual, rank, length, total


# Returning batches with one excess equation (affine/table7_generic_return.py).


class Fall(NamedTuple):
    degree: int
    residual: int
    layer: int
    heads: int


@lru_cache(maxsize=32)
def cone_classes(r, s):
    """Generator counts and row-length sums, grouped by largest variable."""
    classes = [[] for _ in range(r+1)]
    hilbert = profile(r, s)
    cumulative = tuple(accumulate(hilbert))
    for p in range(2, len(hilbert)+1):
        offset = cumulative[min(p, len(hilbert)-1)]
        for j in range(r, 0, -1):
            survive = H(j, s, p)
            g = max(0, H(j, s, p-1)-survive)
            if g:
                mass = g*offset + g*(g+1)//2
                classes[j].append((p, survive, g, offset, mass))
                offset += g
    return tuple(tuple(group) for group in classes)


def cone_masses(r, s, d, caps, endpoints):
    """Count all canonical reducer cones in one weighted prefix recurrence.

    A degree-p head with largest variable j starts a cone with cofactors
    in x_j,...,x_r. At prefix j it contributes g heads at every degree >=p,
    with total row-length weight g*offset + g*(g+1)/2. Existing cones extend
    by a prefix sum when adding x_j. Linearity lets us merge all cones
    before extending them, rather than build a table for each (p,j).

    At the endpoint boundary, whole earlier prefixes use the merged table;
    only the partial generator class still needs its standard-monomial rank.
    """
    result = [[0, 0] for _ in range(d+1)]
    needed = [(b, exp) for b, exp in enumerate(endpoints) if exp is not None]
    if not needed:
        return result
    maximum = max(b for b, _ in needed)
    classes = cone_classes(r, s)
    zero = (0,) * (maximum+1)
    counts, masses = zero, zero
    partial_counts, partial_masses = [zero], [zero]
    for j in range(1, r):
        new_counts, new_masses = [0]*(maximum+1), [0]*(maximum+1)
        for p, _, g, _, mass in classes[j]:
            if p <= maximum:
                new_counts[p] += g
                new_masses[p] += mass
        added_counts = tuple(accumulate(new_counts))
        added_masses = tuple(accumulate(new_masses))
        counts = tuple(old+new if t <= caps[j-1] else 0
                       for t, (old, new) in enumerate(zip(accumulate(counts), added_counts)))
        masses = tuple(old+new if t <= caps[j-1] else 0
                       for t, (old, new) in enumerate(zip(accumulate(masses), added_masses)))
        partial_counts.append(tuple(accumulate(counts)))
        partial_masses.append(tuple(accumulate(masses)))
    for b, exp in needed:
        remaining = b
        count = weight = 0
        for j in range(r, 0, -1):
            if remaining > caps[j-1]:
                break
            for p, survive, g, offset, _ in classes[j]:
                if p > remaining:
                    break
                shift = remaining-p+1
                if shift > exp[j-1]:
                    cut = g
                else:
                    threshold = exp[:j-1] + (exp[j-1]-shift,)
                    cut = max(0, standards_below(j, s, p-1, threshold)-survive)
                count += cut
                weight += cut*offset + cut*(cut+1)//2
            remaining -= exp[j-1]
            if remaining:
                count += partial_counts[j-1][remaining-1]
                weight += partial_masses[j-1][remaining-1]
        result[b] = [count, weight]
    return result


def return_endpoints(layers, d):
    """Start with 1 and the variable multiples of all standards through d-1.

    New reducers enter only with cofactor one, so their tails are already
    included. An old head with maximum variable j permits cofactors only
    in x_j,...,x_r. Equal-degree transitions only decrease grevlex.
    """
    r, s = layers.r, layers.s
    bounds = [0] + [1+layers.tau[b-1] for b in range(1, d+1)]
    old = {}
    for p in range(2, d+1):
        old[p] = []
        for j in range(1, r+1):
            count = H(j, s, p)
            if H(j, s, p-1) > count:
                v = standard(j, s, p-1, count+1)
                old[p].append((j, layers.encode(v)+layers.units[j-1]))
    for n in range(d, 1, -1):
        for p in range(2, n+1):
            a = n-p
            cofactors = []
            for j, head in old[p]:
                unit = layers.units[j-1]
                threshold = (bounds[n]-head+unit-1)//unit
                if threshold <= a*layers.units[r-j]:
                    code = layers.ceiling(a, threshold)
                    if code is not None:
                        cofactors.append(unit*code)
            if cofactors:
                q = min(cofactors)
                for h in range(min(p, len(layers.tau))):
                    bounds[a+h] = min(bounds[a+h], q+layers.tau[h])
    return bounds


@lru_cache(maxsize=256)
def compressed_return(r, s, fall, multiplier=None):
    """Count the return envelope using the prefix caps of its seed layers.

    All J-standard sources of degree e+1 are already heads, either from
    the first fall or (if e=D) vacuously. At degrees <=e, the new reducers
    used on J-standard columns have cofactor one. Thus old-row transitions
    preserve the prefix caps and only the special pair half adds a variable.
    """
    d = fall.layer+1
    layers = LayerBounds(r, s)
    mass = ReducerMass(r, s)
    mask = (1 << layers.bits)-1
    endpoints = [tuple((endpoint // u) & mask for u in layers.units)
                 for endpoint in return_endpoints(layers, d)]
    caps_by_degree = [[] for _ in range(d+1)]
    for j in range(1, r):
        last = len(profile(j, s))-1
        ranks = [sum(H(i, s, p-1) for i in range(j+1, r+1)) for p in range(last+1)]
        for b, caps in enumerate(caps_by_degree):
            seed = min(b, bisect_left(ranks, H(r, s, b-1))) if b else 0
            # If j is below maxvar(g), an old cofactor has empty j-prefix.
            # A sibling in the tail also has maxvar > j, so deleting its
            # last variable exhibits the same prefix on a standard monomial.
            # An x_i multiple adds no factor to prefixes ending before i.
            caps.append(last if multiplier is not None and j < multiplier else max(last, seed))
    tables = {}
    for caps in {tuple(group) for group in caps_by_degree}:
        counts = [1] + [0]*d
        partial = [tuple(accumulate(counts))]
        for cap in caps:
            counts = [v if t <= cap else 0 for t, v in enumerate(accumulate(counts))]
            partial.append(tuple(accumulate(counts)))
        needed = [exp if tuple(group) == caps else None
                  for exp, group in zip(endpoints, caps_by_degree)]
        tables[caps] = partial, cone_masses(r, s, d, (*caps, d), needed)
    width = reducers = weight = 0
    for b, exponents in enumerate(endpoints):
        caps = tuple(caps_by_degree[b])
        partial, old = tables[caps]
        remaining, c = b, 0
        for i in range(r-1, 0, -1):
            remaining -= exponents[i]
            if remaining:
                c += partial[i][remaining-1]
            if remaining > caps[i-1]:
                break
        else:
            c += 1
        used = H(r, s, b) if b == d else fall.heads if b == d-1 else 0
        standard = standards_below(r, s, b, exponents)
        new = min(used, standard)
        old_count, old_weight = old[b]
        assert old_count + standard == c
        width += c
        reducers += old_count + new
        largest_length = sum(profile(r, s)[:b]) + standard
        weight += old_weight + new*largest_length - new*(new-1)//2
    return (width, reducers, r*fall.heads, fall.residual, fall.residual,
            mass.row_length(d), weight)


# Per-assignment work and hybrid guessing (affine/prefix_update_cost.py).


class PrefixUpdates:
    def __init__(self, r, s, *, homogeneous=False):
        self.homogeneous = homogeneous
        self.r, self.s = r, s
        self.mass = ReducerMass(r, s)
        self.maximum = len(profile(r, s)) + 1
        self.prefixes = interior_prefix_counts(r, s, self.maximum)
        self.cutoffs = [len(profile(j, s)) - 1 for j in range(r + 1)]
        self.entries = [[]] + [entering_limits(j, s) for j in range(1, r)]
        self.classes = [[] for _ in range(r + 1)]
        for e in range(2, self.maximum):
            length = H(r, s, e) if homogeneous else self.mass.standard[e]
            for j in range(r, 0, -1):
                survivors = H(j, s, e)
                heads = max(0, H(j, s, e - 1) - survivors)
                if heads:
                    self.classes[j].append((e, survivors, heads, length))
                    length += heads

    def head_mass(self, j, t, entry, d):
        """Sum the lengths of admissible heads born at j, counting each rank."""
        threshold = H(j, self.s, min(entry, self.cutoffs[j - 1]))
        total = 0
        for e, survivors, heads, length in self.classes[j]:
            if e <= t and e < d:
                used = min(heads, max(0, threshold - survivors))
                total += used * length + used * (used + 1) // 2
        return total

    def sparse_parts(self, d, prior, pairs, length, *, reducers_only=False, retained=None):
        r = self.r
        # Unrestricted incoming state before x_1 has no old reducer.
        def step(state, j, cap):
            partial = list(accumulate(state))
            # Entries are at most d. Pad the constant suffix once instead of
            # clipping every lookup in every multiplier state.
            partial.extend([partial[-1]] * (d + 1 - len(partial)))
            return [partial[t] + extra for t, extra in transitions[j][:cap + 1]]

        additions = [()] + [
            [self.head_mass(j, t, entry, d) for t, entry in enumerate(self.entries[j][:d + 1])]
            for j in range(1, r)]
        transitions = [()] + [tuple(zip(self.entries[j], additions[j])) for j in range(1, r)]
        # The final layer sum is an affine functional of the prefix state.
        terminal = [0] * (d + 1)
        constant = 0
        for b in ((d,) if self.homogeneous else range(d + 1)):
            cap = prefix_limit(r, self.s, d, b)
            terminal[cap] += 1
            constant += self.head_mass(r, b, cap, d)
        coeff = list(reversed(list(accumulate(reversed(terminal)))))
        def evaluate(state, coefficients, offset):
            return offset + sum(x * y for x, y in zip(state, coefficients))
        union = [0]
        for j in range(1, r):
            union = step(union, j, min(d, self.cutoffs[j] + 2))
        assembly = min(prior, evaluate(union, coeff, constant))

        if reducers_only:
            return assembly

        # For j >= maxvar(v), all row types share the same trailing caps.
        # Push the final linear functional backwards once through these steps.
        suffix = {r: (coeff, constant)}
        for j in range(r - 1, 0, -1):
            cutoff = self.cutoffs[j]
            cap = min(d, cutoff + 2)
            weights = [0] * (d + 1)
            for t in range(cap + 1):
                weights[self.entries[j][t]] += coeff[t]
                constant += coeff[t] * additions[j][t]
            coeff = list(reversed(list(accumulate(reversed(weights)))))
            suffix[j] = coeff, constant

        low = [0]
        switched = []  # one prefix state for each multiplier x_i, i < j
        work = 0
        groups = []
        counted_pairs = 0
        head_counts = [0] + [max(0, H(j, self.s, d-2) - H(j, self.s, d-1))
                             for j in range(1, r+1)]
        last = max((j for j in range(1, r+1) if head_counts[j]), default=1)
        # The reverse functional already includes all later variables. Once
        # the last pair source is priced, further forward states are unused.
        for j in range(1, last + 1):
            heads = head_counts[j]
            if heads and switched:
                coefficients, offset = suffix[j]
                weights = [min(assembly, evaluate(v, coefficients, offset)) for v in switched]
                work += heads * sum(weights)
                if retained is not None:
                    groups.extend((weight, heads) for weight in weights)
                counted_pairs += heads * len(switched)
            if j < last:
                cutoff = self.cutoffs[j]
                switched = [step(v, j, min(d, cutoff + 1)) for v in [*switched, low]]
                low = step(low, j, min(d, cutoff))
        assert counted_pairs == pairs
        if retained is None:
            return assembly + pairs * length, work
        selected = 0
        remaining = retained
        for weight, count in sorted(groups, reverse=True):
            take = min(remaining, count)
            selected += take * weight
            remaining -= take
            if not remaining:
                break
        assert remaining == 0
        return assembly, work, selected

    def opening_detail(self, d, rank):
        row = refined_batch(self.r, self.s, d, self.mass, self.prefixes, rank)
        c, b, pairs, residual, z, length, weight = row
        assembly, updates = self.sparse_parts(d, weight, pairs, length) if pairs else (0, 0)
        return row, assembly + 2 * updates, updates


def batch_detail(batch, omega, prices=(1, 2)):
    """Return log2 model cost and the sparse coefficient-update count."""
    row, work, updates = batch
    c, b, pairs, residual, rank, length, weight = row
    if not pairs:
        return lg(0), 0
    dense, sparse = batch_prices(*row, omega, work - 2 * updates, updates, prices)
    return (sparse, updates) if sparse < dense else (dense, 0)


def standard_detail(row, omega, prices=(1, 2)):
    pairs, length, mass = row[2], row[5], row[6]
    updates = pairs * mass
    return batch_detail((row, mass + pairs * length + 2 * updates, updates), omega, prices)


@lru_cache(maxsize=32)
def assignment_budgets(r, s):
    """Cache integer matrix budgets independently of exponents and prices.

    Keep only the resulting rows, not the temporary prefix/state objects.
    A bounded cache also permits reuse when printing route diagnostics.
    """
    if not (1 <= r <= s <= N(r, 2)):
        raise ValueError("expected r <= s independent quadratic highest parts")
    budget = PrefixUpdates(r, s)
    regularity = budget.maximum - 1
    stop = budget.maximum if r == s else regularity
    batches = tuple(budget.opening_detail(d, budget.mass.generators[d] if r == s or d < regularity else None)
                    for d in range(3, stop + 1))
    phases, returns = round_budgets(r, s) if r < s else ((), ())
    first, exact_returns = [], []
    if s == r + 1:
        h = profile(r, s)
        D = len(h) - 1
        fall = s - D + 1
        first = list(batches[:-1])
        for d in range(max(3, regularity), fall + 1):
            z = budget.mass.generators[d] + (h[D] if d == fall else 0)
            first.append(budget.opening_detail(d, z))
        for e in range(D, 0, -1):
            live = comb(s, e - 1)
            c, b, p, v, _, length, mass = compressed_return(r, s, Fall(fall, live, e, h[e]))
            assert c - b == v == live and p == r * h[e]
            exact_returns.append((c, b, p, v, h[e - 1], length, mass))
    return regularity, stop, batches, tuple(phases), tuple(returns), tuple(first), tuple(exact_returns)


def assignment(r, s, exponents, *, details=False, prices=(1, 2), diagnostics=None):
    """General and generic one-guess prices, before charging the guesses."""
    regularity, stop, batches, phases, returns, first, exact_returns = assignment_budgets(r, s)
    initial = [(lg(prices[0]) + lg(s * comb(r + 2, 2)) + (w - 2) * lg(min(s, N(r, 2))), 0)
               for w in exponents]
    generic = None
    terms = [[start, *(batch_detail(batch, w, prices) for batch in batches)]
             for start, w in zip(initial, exponents)]
    if r < s:
        for w, values in zip(exponents, terms):
            tail = phases[-1]
            if tail[2]:
                values.append(standard_detail(tail, w, prices))
            for c, h, v, length, mass in returns:
                values.append(return_cost(c, r, h, v, length, mass, w, details=True, prices=prices))

    def summarize(values):
        total = logsum(price for price, _ in values)
        return (total, sum(updates for _, updates in values)) if details else total

    if s == r + 1:
        h = profile(r, s)
        D = len(h) - 1
        fall = s - D + 1
        generic = [summarize([start, *(batch_detail(batch, w, prices) for batch in first),
                              *(standard_detail(row, w, prices) for row in exact_returns)])
                   for start, w in zip(initial, exponents)]
    if diagnostics is not None:
        w = exponents[0]
        diagnostics.append(matrix_record("input", 2, comb(r+2, 2), 0, s, initial[0][0]))
        if generic is not None:
            for d, batch in zip(range(3, fall+1), first):
                diagnostics.append(batch_record("opening", d, batch, w, prices))
            for e, row in zip(range(D, 0, -1), exact_returns):
                diagnostics.append(row_record("return", e+1, row, w, prices))
        else:
            for d, batch in zip(range(3, stop+1), batches):
                diagnostics.append(batch_record("opening", d, batch, w, prices))
            if r < s:
                diagnostics.append(row_record("terminal", regularity+1, phases[-1], w, prices))
                for d, (c, h, v, length, mass) in enumerate(returns, 1):
                    # This is a pooled witness allowance, not a single matrix.
                    cost = return_cost(c, r, h, v, length, mass, w, prices=prices)
                    diagnostics.append(matrix_record("return pool", d, c, c, r*h, cost, pooled=True))
    return [summarize(values) for values in terms], generic


def assignment_price_terms(r, s, exponents):
    """Stream exactly the branch used by hybrid, without constructing other branches.

    Each yield is one nonnegative model contribution, expressed in log2 for
    each exponent. No partial result is stored in the complete-budget cache.
    """
    if not (1 <= r < s <= N(r, 2)):
        raise ValueError("expected an overdetermined residual with independent highest parts")
    yield tuple(lg(s * comb(r+2, 2)) + (w-2)*lg(min(s, N(r, 2))) for w in exponents)
    budget = PrefixUpdates(r, s)
    regularity = budget.maximum - 1
    if s == r+1:
        h = profile(r, s)
        D = len(h)-1
        fall = s-D+1
        for d in range(3, fall+1):
            rank = budget.mass.generators[d] + (h[D] if d == fall else 0)
            batch = budget.opening_detail(d, rank)
            yield tuple(batch_detail(batch, w)[0] for w in exponents)
        for e in range(D, 0, -1):
            live = comb(s, e-1)
            c, b, p, v, _, length, mass = compressed_return(r, s, Fall(fall, live, e, h[e]))
            row = c, b, p, v, h[e-1], length, mass
            yield tuple(standard_detail(row, w)[0] for w in exponents)
    else:
        for d in range(3, regularity+1):
            rank = budget.mass.generators[d] if d < regularity else None
            batch = budget.opening_detail(d, rank)
            yield tuple(batch_detail(batch, w)[0] for w in exponents)
        for d, width, weight in completion_budgets(r, s, budget.mass):
            length = budget.mass.row_length(d)
            residual = budget.mass.standard[d]
            if d == regularity+1:
                pairs = pair_row_budgets(r, s, d-1)[1] // 2
                if pairs:
                    row = width, width, pairs, residual, residual, length, weight
                    yield tuple(standard_detail(row, w)[0] for w in exponents)
            else:
                yield tuple(return_cost(width, r, H(r, s, d-1), residual, length, weight, w)
                            for w in exponents)


@lru_cache(maxsize=256)
def unavoidable_schur_rows(r, s):
    """Opening/one-extra Schur dimensions, without reducer-support geometry.

    Dense and sparse Upper costs both contain these same Schur terms.
    General terminal/return costs are omitted, so their sum is a safe
    partial Upper cost, not the reported Lower width scenario.
    """
    h = profile(r, s)
    regularity = len(h)
    last = regularity-1
    one_extra = s == r+1
    fall = s-last+1 if one_extra else None
    stop = fall if one_extra else regularity
    rows = []
    for d in range(3, stop+1):
        pairs = pair_row_budgets(r, s, d-1)[1] // 2
        if not pairs:
            continue
        generators = sum(max(0, H(j, s, d-1)-H(j, s, d)) for j in range(1,r+1))
        residual = sum(h[:d+1]) + generators
        rank = (generators + (h[last] if d == fall else 0) if one_extra or d < regularity
                else residual)
        rows.append((residual, pairs, rank))
    if one_extra:
        rows.extend((comb(s,e-1), r*h[e], h[e-1]) for e in range(last,0,-1))
    return tuple(rows)


def schur_cost(residual, rows, rank, omega):
    if not rows:
        return -inf
    return lg(residual)+lg(rows)+(omega-2)*lg(max(1,min(rows,residual,rank)))


@lru_cache(maxsize=256)
def square_schur_floor(n, omega):
    """Mandatory Schur work of homogeneous learning and affine replay."""
    h = profile(n,n)
    terms = [lg(c)+(omega-1)*lg(n) for c in (comb(n+1,2),comb(n+2,2))]
    for d in range(3,n+3):
        pairs = pair_row_budgets(n,n,d-1)[1] // 2
        if not pairs:
            continue
        rank = sum(max(0,H(j,n,d-1)-H(j,n,d)) for j in range(1,n+1))
        terms.append(schur_cost(H(n,n,d)+rank,pairs,rank,omega))
        terms.append(schur_cost(sum(h[:d+1])+rank,rank,rank,omega))
    return logsum(terms)


def assignment_schur_floor(r, s, omega):
    initial = lg(s*comb(r+2,2)) + (omega-2)*lg(min(s,N(r,2)))
    return logsum([initial, *(schur_cost(v,p,z,omega) for v,p,z in unavoidable_schur_rows(r,s))])


def shared_schur_floor(q, r, omega):
    s = r+1
    initial = lg(s*comb(r+2,2)) + (omega-2)*lg(s)
    rows = unavoidable_schur_rows(r,s)
    learn = logsum([initial, *(schur_cost(v,p,z,omega) for v,p,z in rows)])
    replay = logsum([initial, *(schur_cost(v,z,z,omega) for v,p,z in rows)])
    return logsum((learn, lg(q)+replay))


def bounded_assignment(r, s, exponents, limits):
    """Complete prices or None for candidates whose accumulated price exceeds a limit.

    Pruning uses only contributions to the Upper model, never the reported
    Lower scenario. A small slack protects close floating-point comparisons.
    Final sums keep the original term order and summation convention.
    """
    terms = [[] for _ in exponents]
    active = [assignment_schur_floor(r, s, w) <= limit+1e-10
              for w, limit in zip(exponents, limits)]
    totals = [None] * len(exponents)
    if not any(active):
        return totals
    for prices in assignment_price_terms(r, s, exponents):
        for i, price in enumerate(prices):
            if active[i]:
                terms[i].append(price)
                total = logsum(terms[i])
                if total > limits[i] + 1e-10:
                    active[i] = False
                else:
                    totals[i] = total
        if not any(active):
            return [None] * len(exponents)
    return [total if live else None for total, live in zip(totals, active)]


@lru_cache(None)
def hybrid(s, q, exponents):
    return hybrid_search(s, q, exponents)


def hybrid_search(s, q, exponents, limits=None):
    """Find each core optimum within an optional external Upper budget.

    None means no core optimum fits the budget. Capped searches are not
    cached as complete results. Successful searches preserve ties at fewer
    guesses, including the zero-guess square baseline.
    """
    if limits is None:
        limits = (inf,) * len(exponents)
    best = []
    for w, limit in zip(exponents, limits):
        if limit != inf and square_schur_floor(s,w) > limit+1e-10:
            best.append((limit, inf))
        else:
            bits = logsum(square_prices(s,w))
            best.append((bits,0) if bits <= limit else (limit,inf))
    admissible_guesses = [k for k in range(s) if s <= N(s-k, 2)]
    # The Hilbert peak only orders the search; it is NOT a pruning bound.
    # An early promising candidate makes the exact partial-sum cutoff useful.
    peaks = {k: lg(max(profile(s-k, s))) for k in admissible_guesses}
    seeds = sorted({min(admissible_guesses, key=lambda k: (k*lg(q)+w*peaks[k], k))
                    for w in exponents} - {0})
    for k in seeds:
        guesses = k*lg(q)
        prices = bounded_assignment(s-k, s, exponents, tuple(bits-guesses for bits, _ in best))
        for i, bits in enumerate(prices):
            if bits is not None:
                best[i] = min(best[i], (guesses+bits, k))
    for k in range(1, s):
        guesses = k * lg(q)
        if guesses >= max(bits for bits, _ in best):
            break
        if s > N(s - k, 2):
            break  # the finite model assumes independent quadratic input pivots
        if k in seeds:
            continue
        prices = bounded_assignment(s-k, s, exponents, tuple(bits-guesses for bits, _ in best))
        for i, bits in enumerate(prices):
            if bits is not None:
                best[i] = min(best[i], (guesses + bits, k))
    return [None if k == inf else (bits, k) for bits, k in best]


# Lower column substitutions (affine/lower_width_scenario.py).


def ceildiv(a, b):
    return (a + b - 1) // b


def opening_seeds(r, s, d):
    # Products with different largest variables cannot coincide. For fixed j,
    # each x_i*v has at most min(d,j-1) choices for the removed x_i.
    # Within the initial quadratic block v/x_j is standard, so at most two.
    block = (isqrt(8*s + 1) - 1) // 2
    total = 0
    for j in range(2, r+1):
        heads = max(0, H(j, s, d-2) - H(j, s, d-1))
        multipliers = min(block, j-1)
        total += max(ceildiv((j-1)*heads, min(d, j-1)),
                     ceildiv((multipliers+1)*heads, 2))
    return total


def extra_width(r, s, d, prime):
    h = profile(r, s)
    D = len(h)-1
    block = (isqrt(8*s+1)-1)//2
    if d == D+1 and prime > D:
        E = len(profile(r-1, s))-1
        return h[D] + ceildiv((min(block, r-1)+1)*(D-E)*(h[D-1]-h[D]), 2)
    return 0


def substitute(row, work, seeds, pivots, extra, w):
    c, b, n, v, z, length, weight = row
    if not n:
        return lg(0)
    width = max(seeds+pivots, extra)
    assert 0 < width <= c and seeds <= b and pivots <= v
    # Preserve the original reducer fraction for unclassified columns, while
    # reserving the known seeds and pivots and respecting both old capacities.
    reducers = min(width-pivots, b, max(seeds, width-v, width*b//c))
    residual = width-reducers
    length = min(length, width)
    dense, sparse = matrix_options(width, reducers, n, residual, min(z, residual),
                                   length, min(weight, reducers*length), w)
    schur = lg(residual)+lg(n)+(w-2)*lg(max(1,min(z,n,residual)))
    return min(dense, sparse, logsum((lg(work), schur)))


def narrow_residual(r, s, prime, omega):
    """Width substitution for an overdetermined generic assignment."""
    ledger = PrefixUpdates(r, s)
    h = profile(r, s)
    last = len(h)-1
    fall = s-last+1 if s == r+1 else None
    terms = [lg(s*comb(r+2, 2)) + (omega-2)*lg(min(s, N(r, 2)))]
    for d in range(3, (fall or last+1)+1):
        pivots = ledger.mass.generators[d] + (h[last] if d == fall else 0)
        rank = None if fall is None and d == last+1 else pivots
        row, work, _ = ledger.opening_detail(d, rank)
        terms.append(substitute(row, work, opening_seeds(r,s,d), pivots,
                                extra_width(r,s,d,prime), omega))
    if fall is None:
        stages, returns = round_budgets(r,s)
        pairs = stages[-1][2]
        if pairs:
            terms.append(min(matrix_options(1,1,pairs,1,1,1,1,omega)))
        terms.extend(return_cost(1,r,count,1,1,1,omega) for _,count,_,_,_ in returns)
    else:
        block = min((isqrt(8*s+1)-1)//2, r)
        for e in range(last,0,-1):
            row = list(compressed_return(r,s,Fall(fall,comb(s,e-1),e,h[e])))
            pairs, length, mass = row[2], row[5], row[6]
            row[4] = h[e-1]
            seeds = max(ceildiv(pairs,min(e+1,r)), ceildiv((block+1)*h[e],2))
            terms.append(substitute(row,(2*pairs+1)*mass+pairs*length,seeds,row[4],0,omega))
    return logsum(terms)


class Batch(NamedTuple):
    """One sparse triangular block and its dense residual work rows."""
    degree: int
    columns: int
    reducers: int
    rows: int
    residual: int
    rank: int
    length: int
    mass: int
    updates: int
    seeds: int = 0

    def narrow(self):
        if self.degree == 2 or not self.rows:
            return self
        c = self.seeds + self.rank
        floor = max(self.seeds, c - self.residual, c * self.reducers // self.columns)
        b = min(c - self.rank, self.reducers, floor)
        length = min(self.length, c)
        mass = min(self.mass, b * length)
        return self._replace(columns=c, reducers=b, residual=c-b, length=length, mass=mass,
                             updates=min(self.updates, self.rows * mass))

    def log_ops(self, omega):
        c, b, k, v, z = self.columns, self.reducers, self.rows, self.residual, self.rank
        if self.degree == 2:
            return lg(c) + (omega - 1) * lg(k)
        if not k:
            return -inf
        triangular = lg(c * b * k) - (3 - omega) * lg(min(b, k)) if b else -inf
        schur = lg(v * k) + (omega - 2) * lg(max(1, min(k, v, z)))
        sparse = lg(self.mass + k * self.length + 2 * self.updates)
        return logsum((schur, min(triangular, sparse)))


def top_row(n, d, ledger, rank):
    """Restrict the class-length sum to degree d for homogeneous learning."""
    cap = prefix_limit(n,n,d,d)
    c = ledger.prefixes[cap]
    v = H(n,n,d)+rank
    slots = c-v
    classes = []
    for length, count, e, j in reducer_classes(n,n):
        if e >= d:
            continue
        if j == n:
            copies = 1
        elif cap >= e:
            copies = comb(n - j + cap - e, n - j)
        else:
            continue
        classes.append((length-ledger.mass.standard[e]+H(n,n,e), copies*count))
    bound = 0
    for length, count in sorted(classes, reverse=True):
        used = min(slots,count)
        bound += length*used
        slots -= used
    length = max(H(n,n,e)+ledger.mass.generators[e] for e in range(d+1))
    return c,c-v,v,length,bound


def square_batch_stream(n):
    affine = PrefixUpdates(n,n)
    top = PrefixUpdates(n,n,homogeneous=True)
    widths = (comb(n + 1, 2), comb(n + 2, 2))
    inputs = [Batch(2, c, 0, n, c, n, c, 0, 0) for c in widths]
    yield inputs[0], inputs[1], inputs[1]
    for d in range(3,n+3):
        z = affine.mass.generators[d]
        c,b,u,v,_,length,prior = refined_batch(n,n,d,affine.mass,affine.prefixes,z)
        if not u:
            continue
        mass,updates,selected = affine.sparse_parts(d,prior,u,length,retained=z)
        seeds = opening_seeds(n,n,d)
        full = Batch(d,c,b,u,v,z,length,mass,updates,seeds)
        replay = full._replace(rows=z,updates=selected,seeds=ceildiv(z,min(d,n)))
        c,b,v,length,prior = top_row(n,d,top,z)
        assembly,updates = top.sparse_parts(d,prior,u,length)
        learn = Batch(d,c,b,u,v,z,length,assembly-u*length,updates,seeds)
        yield learn, replay, full


_square_budgets = {}


def square_batches(n):
    if n not in _square_budgets:
        _square_budgets[n] = tuple(map(list, zip(*square_batch_stream(n))))
    return _square_budgets[n]


def bounded_square_prices(n, omega, limit):
    """Stop a losing square core between degrees; cache only complete budgets."""
    if n not in _square_budgets and limit != inf:
        stages = ([], [], [])
        costs = ([], [])
        for batches in square_batch_stream(n):
            for stage, batch in zip(stages,batches):
                stage.append(batch)
            for terms, batch in zip(costs,batches):
                terms.append(batch.log_ops(omega))
            partial = logsum(logsum(terms) for terms in costs)
            if partial > limit+1e-10:
                return None
        _square_budgets[n] = stages
    prices = tuple(logsum(square_prices(n,omega,narrow)) for narrow in (False,True))
    return prices if prices[0] <= limit+1e-10 else None


def phases(n):
    return square_batches(n)[:2]


def direct_comparison(report):
    """Direct affine F4 on the same square core, without learning a trace."""
    core = report["core"]
    if core is None:
        return None
    batches = square_batches(core)[2]
    omega, q = report["omega"], report["q"]
    upper = logsum(batch.log_ops(omega) for batch in batches)
    lower = logsum(batch.narrow().log_ops(omega) for batch in batches)
    reference = report['methods'].get("5.1", report["best"])
    auxiliary = reference.get("auxiliary", ())
    extra_upper, extra_lower = auxiliary_prices(auxiliary, omega, direct=True)
    upper, lower = logsum((upper, extra_upper)), logsum((lower, extra_lower))
    gates = lg(2*lg(q)**2 + lg(q))
    return dict(equation="direct", auxiliary=auxiliary, core=core, guesses=0, k_out=0,
                log2_field_ops=upper, log2_gate_equivalents=upper+gates,
                log2_upper_field_ops=upper, log2_upper_gate_equivalents=upper+gates,
                log2_lower_field_ops=lower, log2_lower_gate_equivalents=lower+gates)


# Shared traces and WXL block prices (affine/partition_trace_comparison.py).


@lru_cache(None)
def wxl_optimum(q, r, m):
    """1054 Thm. 1, including the minimization over inner guesses."""
    # With t=m remaining variables the coefficient series stays positive.
    costs = []
    for t in range(min(r, m - 1) + 1):
        degree = len(profile(t + 1, m))
        columns = comb(t + degree, degree)
        k = r - t
        costs.append((k * lg(q) + lg(3 * comb(t + 2, 2)) + 2 * lg(columns), k))
    return min(costs)


def wxl(q, r, m):
    return wxl_optimum(q, r, m)[0]


@lru_cache(None)
def square_prices(r, omega, narrow=False):
    return tuple(logsum((batch.narrow() if narrow else batch).log_ops(omega) for batch in stage) for stage in phases(r))


def admissible(n, m, a, b):
    """1054 equations (13)–(16)."""
    if not 0 < sum(a) < m or len(a) != len(b) + 1 or min(a) < 1:
        return False
    used = cross = 0
    for i, size in enumerate(a):
        cross += used * size
        used += size
        if i < len(b):
            remaining = sum(a) - used
            if not 0 <= b[i] < size or n - used < cross + used * remaining + size * b[i]:
                return False
    return cross <= n - m


def selected_batch(row, mass, updates, rows):
    c, b, _, v, rank, length, _ = row
    selected = (c, b, rows, v, rank, length, mass)
    return selected, mass + rows * length + 2 * updates, updates


@lru_cache(maxsize=16)
def one_extra_batches(r):
    """Reusable immutable batches for shared-trace pricing and diagnostics."""
    return tuple(_one_extra_batches(r))


def _one_extra_batches(r):
    """Yield degree, return layer (zero for openings), learning and replay batches."""
    m = r + 1
    h = profile(r, m)
    last = len(h) - 1
    fall = m - last + 1
    budget = PrefixUpdates(r, m)
    for d in range(3, fall + 1):
        rank = budget.mass.generators[d] + (h[last] if d == fall else 0)
        row = refined_batch(r, m, d, budget.mass, budget.prefixes, rank)
        pairs, length, prior = row[2], row[5], row[6]
        if pairs:
            mass, updates, retained_updates = budget.sparse_parts(d, prior, pairs, length,
                                                                  retained=rank)
            yield d, 0, selected_batch(row, mass, updates, pairs), selected_batch(row, mass, retained_updates, rank)
    for e in range(last, 0, -1):
        live = comb(m, e - 1)
        row = list(compressed_return(r, m, Fall(fall, live, e, h[e])))
        row[4] = h[e - 1]
        pairs, rank, mass = row[2], row[4], row[6]
        assert pairs == r * h[e] and row[3] == live
        yield e+1, e, selected_batch(row, mass, pairs * mass, pairs), selected_batch(row, mass, rank * mass, rank)


# Partition sizes and call multiplicities (affine/application_survey.py).


def partition_terms(q, m, a, b):
    outer = m - sum(a)
    visits = outer * lg(q)
    squares = [(sum(a[i+1:]) + linear, lg(a[i])) for i, linear in enumerate(b)]
    inner_sizes = [a[-1]] + [size-linear for size, linear in zip(a[1:], b[1:])]
    squares.extend((size, visits) for size in inner_sizes)
    linear_work = [visits + lg(size * linear**2) for size, linear in zip(a, b)]
    return outer, squares, linear_work


# Round-three survey dimensions identify a modelling preset, not a property of
# an arbitrary system of those dimensions. These entries store no cost values.
PRESETS = {
    (256, 119, 45): ("uov-Ip", "Thomae-Wolf"),
    (16, 160, 64): ("uov-Is", "Thomae-Wolf"),
    (256, 193, 72): ("uov-III", "Thomae-Wolf"),
    (256, 259, 96): ("uov-V", "Thomae-Wolf"),
    (127, 210, 54): ("QR-UOV I", "Hashimoto"),
    (127, 306, 78): ("QR-UOV III", "Hashimoto"),
    (127, 411, 105): ("QR-UOV V", "Hashimoto"),
    (31, 225, 60): ("QR-UOV I (q=31)", "Hashimoto"),
    (16, 64, 64): ("MQOM I", "square"),
    (16, 96, 96): ("MQOM III", "square"),
    (16, 128, 128): ("MQOM V", "square"),
    (16, 880, 80): ("MAYO1", "partition"),
    (16, 1298, 108): ("MAYO3", "partition"),
    (16, 1848, 142): ("MAYO5", "partition"),
    (16, 744, 96): ("SNOVA I-B", "partition"),
    (16, 1032, 120): ("SNOVA III-B", "partition"),
    (16, 1350, 150): ("SNOVA V-B", "partition"),
}

PARTITIONS = {
    "MAYO1": ((19, 12, 8, 6, 2), (16, 10, 6, 5)),
    "MAYO3": ((23, 14, 9, 8, 2, 1), (21, 13, 8, 7, 1)),
    "MAYO5": ((88, 18), (2,)),
    "SNOVA I-B": ((62, 10), (1,)),
    "SNOVA III-B": ((86, 10), (1,)),
    "SNOVA V-B": ((105, 10), (1,)),
}

# Fixed external guesses in the main tables; a single guess on these
# cores uses the shared trace, except in the appendix MQOM rows.
CORE_GUESSES = {
    "uov-Ip": 0, "uov-Is": 12, "uov-III": 1, "uov-V": 1,
    "QR-UOV I": 0, "QR-UOV III": 1, "QR-UOV V": 1,
    "MQOM I": 17, "MQOM III": 21, "MQOM V": 30,
}


# Reference values from the main application tables at omega=2.81.
# Used only by explicit paper verification, never by the default search.
class PaperCase(NamedTuple):
    name: str
    q: int
    n0: int
    s0: int
    lower_gates: float
    upper_gates: float
    guesses: int


PAPER_CASES = {
    1: PaperCase('uov-Ip', 256, 119, 45, 126.76, 136.05, 0),
    2: PaperCase('uov-Is', 16, 160, 64, 166.59, 174.83, 12),
    3: PaperCase('uov-III', 256, 193, 72, 209.96, 215.85, 1),
    4: PaperCase('uov-V', 256, 259, 96, 270.80, 284.86, 1),
    5: PaperCase('QR-UOV I', 127, 210, 54, 145.99, 156.31, 0),
    6: PaperCase('QR-UOV III', 127, 306, 78, 215.02, 226.39, 1),
    7: PaperCase('QR-UOV V', 127, 411, 105, 289.94, 303.59, 1),
    8: PaperCase('MQOM I', 16, 64, 64, 170.63, 177.12, 17),
    9: PaperCase('MQOM III', 16, 96, 96, 246.00, 257.09, 21),
    10: PaperCase('MQOM V', 16, 128, 128, 318.31, 336.28, 30),
    11: PaperCase('MAYO1', 16, 880, 80, 152.32, 152.33, 33),
    12: PaperCase('MAYO3', 16, 1298, 108, 223.22, 223.22, 51),
    13: PaperCase('MAYO5', 16, 1848, 142, 312.34, 322.57, 36),
    14: PaperCase('SNOVA I-B', 16, 744, 96, 221.67, 230.49, 24),
    15: PaperCase('SNOVA III-B', 16, 1032, 120, 277.27, 289.30, 24),
    16: PaperCase('SNOVA V-B', 16, 1350, 150, 349.23, 363.21, 35),
}


def is_prime_power(q):
    if q < 2:
        return False
    divisor = 2
    while divisor * divisor <= q:
        if q % divisor == 0:
            while q % divisor == 0:
                q //= divisor
            return q == 1
        divisor = 3 if divisor == 2 else divisor + 2
    return True


def shared_cost(q, r, prime, omega, *, pure=False, cost_limit=None):
    """Complete prices, or None when partial Upper work exceeds cost_limit."""
    if cost_limit is not None and shared_schur_floor(q,r,omega) > cost_limit+1e-10:
        return None
    s = r + 1
    h = profile(r, s)
    block = min(r, (isqrt(8*s + 1)-1)//2)
    initial = lg(s * comb(r+2, 2)) + (omega-2)*lg(s)
    learn, replay = [[initial], [initial]], [[initial], [initial]]
    batches = one_extra_batches(r) if cost_limit is None else _one_extra_batches(r)
    for d, e, full, retained in batches:
        pairs, rank = full[0][2], full[0][4]
        if e:
            seeds = max(ceildiv(pairs, min(d, r)), ceildiv((block+1)*h[e], 2))
            extra = 0
        else:
            seeds = opening_seeds(r, s, d)
            extra = extra_width(r, s, d, prime)
        for terms, batch, forced, width in (
                (learn, full, seeds, extra),
                (replay, retained, ceildiv(rank, min(d, r)), 0)):
            row, work, _ = batch
            terms[0].append(batch_detail(batch, omega)[0])
            terms[1].append(substitute(row, work, forced, rank, width, omega))
        if cost_limit is not None:
            subtotal = logsum((logsum(learn[0]), lg(q)+logsum(replay[0])))
            if subtotal > cost_limit + 1e-10:
                return None

    verify = lg(4*r*r + 4*s*comb(r+2, 2))
    point = [logsum([*terms[:-1], verify]) for terms in learn]
    fallback = inf if pure else wxl(q, r, s)
    if point[0] < fallback:
        exceptional = point
    else:
        exceptional = (fallback, fallback)
    return [logsum([logsum(l), lg(q)+logsum(a), cost])
            for l, a, cost in zip(learn, replay, exceptional)]


def partition_prices(q, n, m, a, b, prime, omega, *, shared=False, cost_limit=None):
    """Price a partition; an optional Upper cutoff may reject it with None."""
    assert admissible(n, m, a, b)
    outer, squares, linear = partition_terms(q, m, a, b)
    r = a[0] - b[0]
    s = r + outer
    dense = s > N(r, 2)
    if shared:
        assert outer == 1 and r >= 2
        terminals = shared_cost(q, r, prime, omega, pure=True, cost_limit=cost_limit)
        if terminals is None:
            return None
    elif dense:
        width = comb(r+3, 3)
        pairs = r*comb(r, 2) + r*r
        columns = comb(r+2, 2)
        if s < columns:
            raise ValueError("dense terminal budget requires at least as many equations as affine columns")
        price = logsum((lg(s) + (omega-1)*lg(columns), 2*lg(width) + lg(2*pairs),
                        lg(width) + (omega-1)*lg(2*pairs)))
        terminals = [price + outer*lg(q)] * 2
    else:
        if cost_limit is not None and r < s:
            full, = bounded_assignment(r, s, (omega,), (cost_limit-outer*lg(q),))
            if full is None:
                return None
        else:
            general, one = assignment(r, s, (omega,))
            full = one[0] if one is not None else general[0]
        terminals = [outer*lg(q)+v for v in (full, narrow_residual(r,s,prime,omega))]
    costs = []
    for narrow, terminal in zip((False, True), terminals):
        terms = [*linear, terminal]
        for size, calls in squares:
            learn, replay = square_prices(size, omega, narrow)
            terms.append(logsum((learn, calls+replay)))
        costs.append(logsum(terms))
    return costs, outer, (r,s), dense


def core_routes(q, n, m, *, hashimoto=None):
    """Dimension-based square cores; auxiliary entries are (size, call count).

    Hashimoto candidates use k=0 and 1 <= a <= floor(m/2), followed by
    independent guessing on the resulting core. This does not search the
    more general joint reduction/guessing parameters.
    """
    routes = [(m, "square" if n == m else "square slice", ())]
    if q % 2 == 0:
        drop = min(m - 1, max(0, n // m - 1))
        if drop:
            # With Thomae-Wolf enabled, omit the unreduced square slice.
            routes = [(m-drop, "Thomae-Wolf", ())]
    if hashimoto is not None and hashimoto != "auto":
        if type(hashimoto) is not int or not 1 <= hashimoto <= m//2:
            raise ValueError("Hashimoto reduction must be 'auto' or an integer in [1, s0//2]")
        routes = []
    candidates = range(1, m//2+1) if hashimoto == "auto" else (() if hashimoto is None else (hashimoto,))
    for a in candidates:
        if n >= max((a+1)*(m-a+1), a*m-(a-1)**2):
            auxiliary = ((a, m-a+1),) + (((a-1, 1),) if a > 1 else ())
            routes.append((m-a, "Hashimoto", auxiliary))
    if not routes:
        raise ValueError("the specified Hashimoto reduction is not admissible")
    return routes


def auxiliary_prices(auxiliary, omega, *, direct=False):
    """Price independent auxiliary systems; each call includes its own learning."""
    return tuple(logsum(
        lg(calls) + (logsum((batch.narrow() if narrow else batch).log_ops(omega)
                            for batch in square_batches(n)[2]) if direct else
                     logsum(square_prices(n, omega, narrow)))
        for n, calls in auxiliary) for narrow in (False, True))


def remaining_budget(total, overhead):
    """Log2 budget after fixed auxiliary costs, rounded outward for pruning."""
    if total == inf:
        return inf
    # Leave a margin before subtracting nearly equal costs. It only admits
    # extra candidates; final winner comparisons still use the full prices.
    total += 1e-10
    if overhead == -inf:
        return total
    if overhead >= total:
        return -inf
    return total + log2(-expm1((overhead-total)*0.6931471805599453))


def estimate(q, n0, s0, omega, *, paper_only=False, hashimoto=None,
             partition=None, linearizations=None,
             guesses=None, shared_trace=False):
    """Return Upper and matched Lower costs in log2 field operations and gates."""
    if any(type(value) is not int for value in (q, n0, s0)):
        raise ValueError("q, n0 and s0 must be integers")
    if not is_prime_power(q):
        raise ValueError("q must be a prime power")
    if not 1 <= s0 <= n0:
        raise ValueError("the model requires n0 >= s0 >= 1")
    if not isinstance(omega, (int, float)) or not 2 <= omega <= 3 or not isfinite(omega):
        raise ValueError("omega must lie in [2, 3]")

    custom = hashimoto is not None or partition is not None or linearizations is not None or guesses is not None or shared_trace
    if paper_only and custom:
        raise ValueError("paper verification uses fixed settings; custom route options are not allowed")
    if guesses is not None and (type(guesses) is not int or guesses < 0):
        raise ValueError("guesses must be a nonnegative integer")
    if partition is None and linearizations is not None:
        raise ValueError("--linearizations requires --partition")
    if partition is not None:
        if hashimoto is not None or guesses is not None:
            raise ValueError("an explicit partition cannot be combined with Hashimoto or guesses")
        partition = tuple(partition)
        linearizations = tuple(linearizations) if linearizations is not None else (0,)*(len(partition)-1)
        if (len(partition) < 2 or any(type(v) is not int for v in (*partition, *linearizations))
                or not admissible(n0, s0, partition, linearizations)):
            raise ValueError("the specified partition and linearizations are not admissible")
        if shared_trace and (s0-sum(partition) != 1 or partition[0]-linearizations[0] < 2):
            raise ValueError("a shared terminal requires one outer guess and at least two residual variables")
    else:
        if shared_trace:
            if guesses not in (None, 1):
                raise ValueError("shared traces require exactly one guess")
            guesses = 1

    name, reduction = None, "square" if n0 == s0 else "square slice"
    core = s0
    if paper_only:
        name, reduction = PRESETS.get((q, n0, s0), (None, reduction))
        if name not in CORE_GUESSES and name not in PARTITIONS:
            raise ValueError("these dimensions have no row in the current application tables")
        if reduction == "Thomae-Wolf":
            core = s0 - 1
        elif reduction == "Hashimoto":
            drop = max(a for a in range(1, s0//2+1)
                       if n0 >= max((a+1)*(s0-a+1), a*s0-(a-1)**2))
            core = s0 - drop
    prime = next((d for d in range(2, isqrt(q)+1) if q % d == 0), q)
    gates = lg(2*lg(q)**2 + lg(q))
    methods = {}
    core_orders = {}
    survey = None

    def record(eq, costs, guesses, paper=False, *, route_order=None, **details):
        nonlocal survey
        full, narrow = costs
        row = dict(equation=eq, log2_field_ops=full, log2_gate_equivalents=full+gates,
                   log2_upper_field_ops=full, log2_upper_gate_equivalents=full+gates,
                   log2_lower_field_ops=narrow, log2_lower_gate_equivalents=narrow+gates,
                   log2_narrow_field_ops=narrow, log2_narrow_gate_equivalents=narrow+gates,
                   guesses=guesses, k_out=guesses, **details)
        if paper:
            survey = row
        if (eq not in methods or full < methods[eq]["log2_field_ops"] or
                (route_order is not None and full == methods[eq]["log2_field_ops"]
                 and route_order < core_orders[eq])):
            methods[eq] = row
            if route_order is not None:
                core_orders[eq] = route_order

    @lru_cache(None)
    def core_price(core, k, shared=False):
        if not k:
            return [logsum(square_prices(core, omega, mode)) for mode in (False, True)]
        r = core-k
        if shared:
            return shared_cost(q,r,prime,omega)
        general, one = assignment(r,core,(omega,))
        full = one[0] if one is not None else general[0]
        return [k*lg(q)+v for v in (full, narrow_residual(r,core,prime,omega))]

    # The main QR-UOV V row uses a shared terminal partition; the two
    # appendix exponent groups retain their fixed Hashimoto-core route.
    main_qr_partition = paper_only and name == "QR-UOV V" and omega not in (2.37, 2.25)
    if paper_only and name in CORE_GUESSES and not main_qr_partition:
        k = CORE_GUESSES[name]
        if omega in (2.37, 2.25):
            k = int(name != "uov-Ip")
        shared = k == 1 and not name.startswith("MQOM")
        eq = "5.3" if shared else ("5.2" if k else "5.1")
        record(eq, core_price(core, k, shared), k, paper=True, core=core)

    def add_partition(a, b, *, paper=False, shared=False):
        # Preserve the best of each reported method, not just the global best.
        incumbent = methods.get("5.4")
        limit = incumbent["log2_upper_field_ops"] if incumbent and not paper else None
        result = partition_prices(q,n0,s0,a,b,prime,omega,shared=shared,cost_limit=limit)
        if result is None:
            return
        prices, k, residual, dense = result
        record("5.4", prices, k, paper, partition=a, linearizations=b, residual=residual,
               full_quadratic_rank=dense, shared_terminal=shared)

    fixed = PARTITIONS.get(name) if paper_only else None
    if fixed:
        add_partition(*fixed, paper=True)
    if main_qr_partition:
        add_partition((101, 3), (0,), paper=True, shared=True)
    if partition is not None:
        add_partition(partition, linearizations, shared=shared_trace)
        core, reduction = None, "specified partition"
    if not paper_only and partition is None:
        routes = [(i, *route, auxiliary_prices(route[2], omega))
                  for i, route in enumerate(core_routes(q, n0, s0, hashimoto=hashimoto))]
        if guesses is not None and any(guesses >= route[1] or (shared_trace and route[1] < 3) for route in routes):
            raise ValueError("guesses must be smaller than every selected core; shared traces need a core of size at least three")
        # A cheap proxy orders work only; no candidate is excluded by it.
        routes.sort(key=lambda item: (logsum((omega*item[1], item[4][0])), item[0]))
        completed_hybrids = {}
        completed_shared = {}
        for route_order, candidate_core, candidate_reduction, auxiliary, overhead in routes:
            def limit_for(eq):
                incumbent = methods.get(eq)
                return remaining_budget(incumbent["log2_upper_field_ops"], overhead[0]) if incumbent else inf

            def core_record(eq, k, prices):
                prices = [logsum((price, extra)) for price, extra in zip(prices, overhead)]
                record(eq, prices, k, route_order=route_order, core=candidate_core,
                       reduction=candidate_reduction, auxiliary=auxiliary)

            if guesses is not None:
                eq = "5.3" if shared_trace else ("5.2" if guesses else "5.1")
                core_record(eq, guesses, core_price(candidate_core, guesses, shared_trace))
                continue

            limit = limit_for("5.1")
            if limit == inf or square_schur_floor(candidate_core,omega) <= limit+1e-10:
                prices = bounded_square_prices(candidate_core,omega,limit)
                if prices is not None:
                    core_record("5.1", 0, prices)
            limit = limit_for("5.2")
            result = completed_hybrids.get(candidate_core)
            if result is None and limit != -inf:
                result, = hybrid_search(candidate_core, q, (omega,), (limit,))
                if result is not None:
                    completed_hybrids[candidate_core] = result
            if result is not None:
                bits, k = result
                if k and bits <= limit:
                    core_record("5.2", k, core_price(candidate_core, k))
            if candidate_core >= 3:
                limit = limit_for("5.3")
                prices = completed_shared.get(candidate_core)
                if prices is None and limit != -inf:
                    prices = shared_cost(q, candidate_core-1, prime, omega,
                                         cost_limit=None if limit == inf else limit)
                    if prices is not None:
                        completed_shared[candidate_core] = prices
                if prices is not None and prices[0] <= limit:
                    core_record("5.3", 1, prices)
        # Keep summary and cross-method ties independent of search order.
        methods = dict(sorted(methods.items()))
        # The direct comparison uses the same reduction as learning/replay.
        reference = methods.get("5.1", min(methods.values(), key=lambda row: row["log2_field_ops"]))
        core = reference["core"]
        reduction = reference["reduction"]
    if fixed or main_qr_partition:
        reduction = "partition"
    best = min(methods.values(), key=lambda row: row["log2_field_ops"])
    return dict(q=q, n0=n0, s0=s0, omega=omega, preset=name, reduction=reduction,
                core=None if (fixed or main_qr_partition) and paper_only else core, methods=methods,
                best=best, survey_best=survey)


def matrix_record(kind, degree, columns, reducers, targets, cost, *, pooled=False):
    return dict(kind=kind, degree=degree, columns=columns, reducers=reducers,
                targets=targets, cost=cost, pooled=pooled)


def batch_record(kind, degree, batch, omega, prices=(1, 2)):
    row = batch[0]
    return matrix_record(kind, degree, *row[:3], batch_detail(batch, omega, prices)[0])


def row_record(kind, degree, row, omega, prices=(1, 2)):
    return matrix_record(kind, degree, *row[:3], standard_detail(row, omega, prices)[0])


def route_diagnostics(report, route):
    """Upper model ledger; multiplicities affect work, not sequential peak size.

    Pooled returns and dense terminal allowances are explicitly marked: their
    row budgets need not occur together in one actual F4 matrix.
    """
    q, w = report['q'], report['omega']
    stages = []

    def add(name, rows, calls=0):
        stages.append(dict(name=name, rows=[row for row in rows if row['cost'] != -inf], calls=calls))

    def square(n, calls=0, name="square", independent=False):
        repeats = (calls if independent else 0, calls)
        for label, batches, repeat in zip(("learning", "replay"), phases(n), repeats):
            add(f"{name} n={n} {label}", [
                matrix_record("input" if b.degree == 2 else "opening", b.degree,
                              b.columns, b.reducers, b.rows, b.log_ops(w)) for b in batches], repeat)

    def residual(r, s, calls):
        rows = []
        assignment(r, s, (w,), diagnostics=rows)
        add(f"residual r={r}, s={s}", rows, calls)

    def shared(r, pure=False):
        s = r+1
        initial = lg(s*comb(r+2, 2)) + (w-2)*lg(s)
        learn = [matrix_record("input", 2, comb(r+2, 2), 0, s, initial)]
        replay = list(learn)
        for d, e, full, retained in one_extra_batches(r):
            kind = "return" if e else "opening"
            learn.append(batch_record(kind, d, full, w))
            replay.append(batch_record(kind, d, retained, w))
        add(f"shared r={r} learning", learn)
        add(f"shared r={r} replay", replay, lg(q))
        verify = lg(4*r*r + 4*s*comb(r+2, 2))
        point = logsum([*(row['cost'] for row in learn[:-1]), verify])
        fallback = inf if pure else wxl(q, r, s)
        if point < fallback:
            add("exceptional solution branch", learn[:-1] + [
                matrix_record("verification", None, 0, 0, 0, verify)])
        else:
            add("exceptional WXL fallback", [matrix_record("WXL cost", None, 0, 0, 0, fallback)])

    eq = route['equation']
    for n, calls in route.get('auxiliary', ()):
        if eq == "direct":
            add(f"reduction auxiliary n={n} direct", [
                matrix_record("input" if b.degree == 2 else "opening", b.degree,
                              b.columns, b.reducers, b.rows, b.log_ops(w))
                for b in square_batches(n)[2]], lg(calls))
        else:
            square(n, lg(calls), "reduction auxiliary", independent=True)
    if eq == "direct":
        n = route['core']
        add(f"direct affine n={n}", [
            matrix_record("input" if b.degree == 2 else "opening", b.degree,
                          b.columns, b.reducers, b.rows, b.log_ops(w))
            for b in square_batches(n)[2]])
    elif eq == "5.1":
        square(route['core'])
    elif eq == "5.2":
        residual(route['core']-route['guesses'], route['core'], route['guesses']*lg(q))
    elif eq == "5.3":
        shared(route['core']-1)
    else:
        a, b = route['partition'], route['linearizations']
        outer, squares, linear = partition_terms(q, report['s0'], a, b)
        for i, (n, calls) in enumerate(squares, 1):
            square(n, calls, f"auxiliary {i}")
        add("linearisation (all assignments)", [
            matrix_record("linear work", None, 0, 0, 0, logsum(linear))])
        r, s = route['residual']
        if route['shared_terminal']:
            shared(r, pure=True)
        elif route['full_quadratic_rank']:
            c, width = comb(r+2, 2), comb(r+3, 3)
            pairs = r*comb(r, 2)+r*r
            cost = logsum((2*lg(width)+lg(2*pairs), lg(width)+(w-1)*lg(2*pairs)))
            add(f"dense terminal r={r}, s={s}", [
                matrix_record("input", 2, c, 0, s, lg(s)+(w-1)*lg(c)),
                matrix_record("degree <=3 pool", 3, width, width, 2*pairs, cost, pooled=True)
            ], outer*lg(q))
        else:
            residual(r, s, outer*lg(q))
    return stages


def method_label(row):
    names = {
        "5.1": "Square F4 (learn + replay)",
        "direct": "Direct affine F4",
        "5.2": "Hybrid F4",
        "5.3": "Shared-trace F4",
        "5.4": "Partitioned F4",
    }
    return names[row["equation"]]


def print_diagnostics(report, route, verbosity):
    stages = route_diagnostics(report, route)
    total = logsum(logsum(row['cost'] for row in stage['rows']) + stage['calls'] for stage in stages)
    if abs(total-route['log2_upper_field_ops']) > 1e-8:
        raise RuntimeError("diagnostic ledger does not match the Upper estimate")
    print(f"\nUpper matrix budgets for {method_label(route)}; all sizes and costs below are log2.")
    print("Rows = reducers + target rows; storage = dense rows*columns*ceil(log2(q)) bits.")
    print("Storage is a dense envelope, not the paper's sparse storage or total process memory.")
    print("Repeated solves are sequential; multiplicities scale work only. Pools are aggregate allowances.")
    peaks = []
    for stage in stages:
        rows, calls = stage['rows'], stage['calls']
        if not rows:
            continue
        print(f"  {stage['name']}: log2 calls={calls:.4f}, "
              f"log2 field ops/call={logsum(row['cost'] for row in rows):.4f}, "
              f"log2 total={logsum(row['cost'] for row in rows)+calls:.4f}")
        matrices = [row for row in rows if row['columns'] and not row['pooled']]
        def storage(row):
            return lg((row['reducers']+row['targets'])*row['columns']*((report['q']-1).bit_length()))
        if matrices:
            peak = max(matrices, key=storage)
            peaks.append((storage(peak), stage['name'], peak))
            print(f"    peak columns={max(lg(row['columns']) for row in matrices):.4f}; "
                  f"peak rows={max(lg(row['reducers']+row['targets']) for row in matrices):.4f}; "
                  f"peak dense bits={storage(peak):.4f} at {peak['kind']} d={peak['degree']} "
                  f"(rows={lg(peak['reducers']+peak['targets']):.4f}, columns={lg(peak['columns']):.4f})")
        if verbosity >= 2:
            header = "    degree  kind                   rows    columns   reducers    targets"
            if verbosity >= 3:
                header += "   ops/call  ops* calls"
            print(header)
            for row in rows:
                degree = "-" if row['degree'] is None else str(row['degree'])
                counts = [row['reducers']+row['targets'], row['columns'], row['reducers'], row['targets']]
                line = f"    {degree:>6}  {row['kind']:20}" + "".join(f"{lg(n):11.4f}" if n else f"{'-':>11}" for n in counts)
                if verbosity >= 3:
                    line += f"{row['cost']:11.4f}{row['cost']+calls:11.4f}"
                print(line)
    if peaks:
        bits, name, row = max(peaks, key=lambda item: item[0])
        print(f"  Peak dense bits across explicit batches: {bits:.4f} ({name}, d={row['degree']}).")
    if any(row['pooled'] for stage in stages for row in stage['rows']):
        print("  Pooled rows are excluded from explicit-batch peaks; these peaks do not cover the pooled phases.")
    print(f"  Ledger total: {total:.4f} log2 field operations (matches Upper).")


def list_paper_cases():
    print(f"{'ID':>3}  {'Paper case':14} {'n0':>5} {'s0':>5} {'q':>5}")
    for number, case in PAPER_CASES.items():
        print(f"{number:3d}  {case.name:14} {case.n0:5d} {case.s0:5d} {case.q:5d}")


def check_paper_cases(ids=None, verbosity=1):
    """Check the printed main-table F4 values and guesses at omega=2.81."""
    selected = list(dict.fromkeys(ids or PAPER_CASES))
    passed = 0
    if verbosity:
        print("Paper results at omega=2.81; log2 field operations (gate equivalents in parentheses).")
        print(f"{'ID':>3}  {'Paper case':14} {'Lower':>21} {'Upper':>21} {'k_out':>5}")
    for number in selected:
        case = PAPER_CASES[number]
        report = estimate(case.q, case.n0, case.s0, 2.81, paper_only=True)
        row = report['survey_best']
        # The paper prints gate-equivalent logarithms to two decimal places.
        matches = (abs(row['log2_lower_gate_equivalents']-case.lower_gates) <= 0.005+1e-10
                   and abs(row['log2_upper_gate_equivalents']-case.upper_gates) <= 0.005+1e-10
                   and row['k_out'] == case.guesses)
        passed += matches
        if verbosity:
            lower = f"{row['log2_lower_field_ops']:.4f} ({row['log2_lower_gate_equivalents']:.2f})"
            upper = f"{row['log2_upper_field_ops']:.4f} ({row['log2_upper_gate_equivalents']:.2f})"
            print(f"{number:3d}  {case.name:14} {lower:>21} {upper:>21} {row['k_out']:5d}", flush=True)
        else:
            print(f"{number:3d}  {case.name:14} Upper: 2^{row['log2_upper_field_ops']:.4f} field operations "
                  f"(2^{row['log2_upper_gate_equivalents']:.4f} gate equivalents)", flush=True)
        if not matches:
            print(f"     Paper mismatch; expected log2 gate equivalents: Lower={case.lower_gates:.2f}, "
                  f"Upper={case.upper_gates:.2f}, k_out={case.guesses}.")
        if verbosity >= 2:
            print_diagnostics(report,row,verbosity)
    return passed == len(selected)


def comma_integers(value):
    try:
        return tuple(int(item) for item in value.split(","))
    except ValueError as exc:
        raise argparse.ArgumentTypeError("expected comma-separated integers") from exc


def hashimoto_parameter(value):
    if value == "auto":
        return value
    try:
        return int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("expected 'auto' or an integer reduction") from exc


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("n0", type=int, nargs="?", help="number of public affine variables")
    parser.add_argument("s0", type=int, nargs="?",
                        help="number of public quadratic equations (default: n0)")
    parser.add_argument("q", type=int, nargs="?", help="finite field order (default: 256)")
    parser.add_argument("omega", type=float, nargs="?",
                        help="linear algebra exponent in [2, 3] (default: 2.81)")
    parser.add_argument("-v", "--verbosity", type=int, choices=range(4), default=1,
                        help="0: final Upper only; 1: summary (default); 2: peaks and batch dimensions; 3: batch costs")
    parser.add_argument("--hashimoto", type=hashimoto_parameter, metavar="A|auto",
                        help="select reduction A, or search admissible Hashimoto cores alongside the baseline")
    parser.add_argument("--partition", type=comma_integers, metavar="A0,A1,...", help="price only this block configuration")
    parser.add_argument("--linearizations", type=comma_integers, metavar="B0,B1,...", help="partition linearizations (default: all zero)")
    parser.add_argument("--guesses", type=int, metavar="K", help="use a fixed core guess count instead of searching")
    parser.add_argument("--shared-trace", action="store_true", help="use one-guess shared traces on the core or explicit partition terminal")
    paper = parser.add_mutually_exclusive_group()
    paper.add_argument("--list-paper", action="store_true", help="list numbered main-table cases")
    paper.add_argument("--check-paper", nargs="*", type=int, choices=tuple(PAPER_CASES), metavar="ID",
                       help="verify main-table F4 results at omega=2.81; no IDs means all cases")
    args = parser.parse_args()
    route_options = dict(hashimoto=args.hashimoto,
                         partition=args.partition, linearizations=args.linearizations,
                         guesses=args.guesses, shared_trace=args.shared_trace)
    if args.list_paper or args.check_paper is not None:
        if any(value is not None and value is not False for value in route_options.values()):
            parser.error("paper commands use fixed settings; custom route options are not allowed")
        if any(getattr(args,name) is not None for name in ("n0","s0","q","omega")):
            parser.error("paper case IDs replace the positional dimensions and exponent")
        if args.list_paper:
            list_paper_cases()
            return
        raise SystemExit(0 if check_paper_cases(args.check_paper,args.verbosity) else 1)
    if args.n0 is None:
        parser.print_help()
        return
    defaults = []
    for name, value in (("s0", args.n0), ("q", 256), ("omega", 2.81)):
        if getattr(args, name) is None:
            setattr(args, name, value)
            defaults.append(f"{name}={value}")
    if defaults and args.verbosity:
        print("Using defaults: " + ", ".join(defaults), flush=True)
    try:
        report = estimate(args.q, args.n0, args.s0, args.omega, **route_options)
    except ValueError as exc:
        parser.error(str(exc))
    if args.verbosity == 0:
        best = report['best']
        print(f"Upper: 2^{best['log2_upper_field_ops']:.4f} field operations "
              f"(2^{best['log2_upper_gate_equivalents']:.4f} gate equivalents)")
        return
    print(f"q={args.q}  n0={args.n0}  s0={args.s0}  omega={args.omega:g}")
    if report["core"] is not None:
        print(f"Square baseline: {report['reduction']} | core: {report['core']}")
    else:
        print("Route: specified partition")
    print("Gate equivalents per field operation: 2*(log2 q)^2 + log2 q.")
    if "square slice" in report["reduction"]:
        print("Square-core pricing assumes one successful specialization of the surplus variables.")
    print("Lower and Upper refer to F4 matrix column counts. The Lower estimate gives no lower bound on attack complexity.")
    print(f"{'Method':28} {'F4 (Lower)':>11} {'F4 (Upper)':>12} {'k_out':>8}"
          "    [log2 field operations]")

    def show(row):
        print(f"{method_label(row):28} {row['log2_lower_field_ops']:11.4f}"
              f" {row['log2_upper_field_ops']:12.4f} {row['k_out']:8d}"
              f"    (log2 gate equivalents: Lower={row['log2_lower_gate_equivalents']:.4f},"
              f" Upper={row['log2_upper_gate_equivalents']:.4f})")
        if row.get("full_quadratic_rank"):
            print("       Assumes full quadratic column rank on every assignment.")

    comparison = direct_comparison(report)
    if comparison is not None:
        show(comparison)
    for eq in sorted(report["methods"]):
        show(report["methods"][eq])
    best = report["best"]
    print(f"Lowest Upper estimate among explored routes: {method_label(best)}, "
          f"2^{best['log2_upper_field_ops']:.4f} field operations "
          f"(2^{best['log2_upper_gate_equivalents']:.4f} gate equivalents).")
    if args.verbosity >= 2:
        if comparison is not None:
            print_diagnostics(report, comparison, args.verbosity)
        print_diagnostics(report, report['best'], args.verbosity)


if __name__ == "__main__":
    main()
