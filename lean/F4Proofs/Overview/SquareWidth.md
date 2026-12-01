# Square MQ reachability (Conjecture 20)

The uniform bound is stated as `F4Support.SquareMQ.SquareMQWidth` in
[Reachability.lean](../Staircase/Reachability.lean). The hypotheses are an upward-closed
monomial ideal, the almost-revlex condition on minimal generators, and the
binomial Hilbert profile. The inductive definition of reachability admits
every admissible divisor and every ordinary-echelon tail. At degree two it
starts with the full quadratic slice.

**Verification status.** `width_all` proves the strict bound for every square staircase in dimension $m\ge2$ at every degree. `squareMQWidth` establishes the uniform proposition, and `roundColumns_width` includes the F4 column comparison. The proof joins `width_through_512`, the kernel-certified interval 513–4999, and `width_large`. The asymptotic peak bound is `peakReachability_isBigO`. [Uniform theorem](../Width/UniformWidth.lean) · [Large dimensions](../Width/LargeWidth.lean)

`width_through_512` gives the bound in every degree for $2\le m\le512$.
The five-row scan covers all eligible orders at $301\le m\le500$ and
at $m=760,882$. The shorter scan of orders $11k<m$ covers $501\le m\le512$. The independent theorem `width_724` covers $m=724$.
[Finite width](../Width/FiniteWidth.lean) · [Rolling scan and soundness](../Finite/Checks/FiniteRows.lean) · [Order blocks](../Finite/Checks/OrderBlocks.lean) · [Shorter scan](../Finite/Checks/LongOrders.lean) · [Dimension 724](../Width/Width724.lean)

The packed checker certifies individual dimensions in 513–4999. The saved kernel certificates cover all 4487 dimensions. [Packed scan and soundness](../Finite/Checks/PackedRanks.lean) · [Single-worker build commands](../../../certificates/RUN_ALL_CHECKS.md)

For the peak over $2\le d\le m+2$, `peakReachability_rate` proves that its binary logarithm divided by $m$ tends to one. The symbolic preprocessing model satisfies `roundColumns_subset_reachable` under the manuscript's pair-selection and Schur row-support conditions. [Peak rate](../Width/PeakRate.lean) · [F4 column inclusion](../Algorithm/F4Columns.lean)

`width_nine_twenty_fifths` proves the strict bound for every $m\ge2$ when
$25d\le9m$ or $16m+100\le25d$. [Degree bands](../Width/DegreeBands.lean)

`width_outer_degrees` gives the stronger bound of at most $2^m$ in every
dimension when $4d\le m$ or $3m+16\le4d$.

**Overdetermined systems.** For $s>m\ge2$, `Over.Staircase` assumes almost-revlex and the positive-truncated Hilbert row. `Over.degree_bound` proves the degree-wise column and reachability comparisons, the envelope count, and its signed coefficient formula. `Over.vanishing` and `Over.peak_bounds` give the cutoff and both peak estimates. The ambient square model is constructed in Lean. [Theorems](../Overdetermined/Overdetermined.lean) · [Existence](../Overdetermined/OverLift.lean) · [Restriction](../Overdetermined/OverRestriction.lean) · [Chain exits](../Overdetermined/OverPeak.lean)

**Conditional width theorem.** Under the two row estimates of Theorem 6, the closure proof covers every reducer and shared cofactor.
`witnessEnvelope_step` preserves the degree, last-variable power, prefix
envelope and all row alternatives. At a positive defect it constructs the
new grevlex witness or excludes the divisor using the source witness and
the actual drop. `reach_witnessEnvelope` lifts this result to every finite
reachability derivation. [Closure induction](../Closure/WitnessClosure.lean) · [Signed defects and trigger orders](../Closure/MirrorSteps.lean)

The real polynomial–Gamma interpolation agrees with the signed coefficients
at every natural degree and with each nonempty prefix slice. The polynomial
roots interlace across orders, with a gap greater than one between consecutive
roots of the same order. The first root lies in $(D_j,D_j+1]$. Strict
log-concavity of the height gives a unique peak and a unique opposite-branch
point of equal height. Rounding its displacement gives the integer threshold
even when the mirror index is zero. The integer peak has its own rounding
bound. [Interpolation](../Mirror/MirrorInterpolation.lean) · [Roots](../Mirror/MirrorRoots.lean) · [Branches and rounding](../Mirror/MirrorBranches.lean)

`mirrorDisplacement_strictConvex` proves **L1 in every dimension** on the
actual rows of span at least two. Consequently
`squareMQWidth_of_exceptional_ranks` requires only the triggered rank
comparisons (6.1a,b) of L2. A direct grevlex exclusion also suffices
in Configuration II. [Strict convexity and width](../Mirror/VerifiedMirror.lean)

For L1, the signed recurrence gives $7k\le m$ on eligible rows and
the parameter bounds in all three regimes. The real recurrence at the
first root gives $h_k''(r_{k,1})\le0$ directly. The height has negative
curvature from the peak up to the first root, and positive curvature on
$(-1,0]$. [Span and parameters](../Hilbert/SpanRegimes.lean) · [Endpoint curvature](../Mirror/MirrorEndpoint.lean) · [Degree derivatives](../Mirror/MirrorDerivatives.lean)

Write $G=\log h_k$ in the degree coordinate. The reciprocal-Gamma series
gives $G''<0$ and strictly decreasing $G'''$.
The function $G'-\sqrt{-G''}$ also strictly decreases. The zero test
then gives the strict comparison of $Q=G'^2/(-G'')$ at equal heights.
At the peak, the opposite point has derivative $-1$ and the displacement
has derivative $2$. Together these results give strict convexity of the
displacement, which supplies the discrete chord estimate used in the width proof.
[Gamma series](../Mirror/GammaSeries.lean) · [Zero test](../Mirror/MirrorInflection.lean) · [Peak](../Mirror/MirrorPeak.lean) · [Convexity](../Mirror/MirrorConvexity.lean)

At the possible positive zero of $G'''$, the reflected coordinate satisfies
$0<g<89/100$ and $\lambda\le2g^4/(1-g^2)^2$. The cutoff recurrence gives
$\alpha_{k,1}/c'\le7/11$ in all three regimes. The Gamma bounds and the first
three root moments reduce the zero test to (5.1). The finite positive-term
log series and the rational brackets give the strict inequality $G'>\sqrt{-G''}$ there.
[Gamma bounds](../Mirror/GammaBounds.lean) · [Root moments](../Mirror/CurvatureZero.lean) · [Zero location](../Mirror/CurvatureLocation.lean) · [Real interval comparison](../Mirror/CurvatureNumerics.lean)

For C1 in the large-dimensional L2 argument, each eligible row has
one inflection between zero and the peak. The height has positive
curvature before it and negative curvature after it up to the first
root. The derivative of the height is strictly log-concave on the
increasing branch. [Inflection and log-concavity](../Mirror/LeftCurvature.lean)

Configuration I satisfies the keep comparison in every dimension by unimodality of the derivative. In Configuration II both sides are covered for $900k\le m$. At $250k\ge3m$ the span cutoffs and linear inequalities for peak-adjacent heights exclude every trigger.
[Configuration I](../Ranks/ConfigOneKeep.lean) · [Small orders](../Ranks/SmallOrderRank.lean) · [High orders](../Ranks/HighOrderRank.lean)

For the increasing side of both M4a and M4b, `configTwoCertificate_inc_large`
proves the required rank certificate for every $m\ge5000$, $250k\le3m$ and
$p_y+2\le D_2$. Reflection of a unit interval bounds the integer peak by
$2B(p_y)$. A constant ratio barrier gives a rank ceiling of $193381/97600$,
while the keep ratio exceeds two. [Uniform increasing-side proof](../Ranks/IncreasingKeep.lean)

For the decreasing side of M4b, the L1 zero test gives strict increase of
the normalized derivative on the positive rising branch. Cauchy's mean
value theorem gives a quadratic lower bound for the actual keep ratio.
The forward ratio recurrence locates the first crossing and tests its
preceding ratio against the available height. Past the fourth cutoff the
sharper T10 correction is $2(1-1/W)^2$. The individual-cell theorem yields
the rank certificate from the row bounds and rational crossing evidence.
The rational verifier generates 550 records with a strict comparison factor above 1.006.
The fixed-total-degree recurrence in the order coordinate certifies the cutoff. Forward and backward iteration in degree certifies the gap and the coefficient ratios for the actual row. [Order cutoff](../Hilbert/OrderCutoff.lean) · [Row bounds](../Finite/Checks/DecRow.lean) · [Checked cover](../Finite/Checks/MiddleCells.lean)
[Cell hypotheses and endpoint selection](../Finite/Checks/M4bCell.lean) · [Certificate replay](../../../certificates/RUN_ALL_CHECKS.md#replaying-the-discrete-m4b-certificates-in-lean)
[Actual keep and rank comparison](../Ranks/DecreasingKeep.lean) · [Crossing certificate](../Ranks/RankGrowth.lean) · [Two rank ceilings](../Ranks/OneStepBound.lean)

[RowClosure.lean](../Closure/RowClosure.lean) proves that a generator at offset $y<a$
can divide a source at offset $a$ only if $B(a)\le T(y)+a-y+2$. The head
contributes at most $T(y)$ to the exponent and its cofactor has prefix degree
$a-y+2$. [DivisorCertificate.lean](../Ranks/DivisorCertificate.lean) constructs a
candidate table, checks its propagation and compression inequalities, and
proves `width_of_divisor_check` for any dimension passing the check.
At $m=252$ the corrected table gives $B(2)=4$, closing the former
exception for every degree. At $m=724$ five feasible moves imply $B(2)\le1$,
while compression requires $B(2)\ge2$. The contradiction applies to
every table satisfying these particular rules. [VerifiedWidth.lean](../Width/VerifiedWidth.lean)

At $m=724$ the obstructed prefix has a certificate for the pair of exponents
$(e_{723},e_{722})$ in lexicographic order. Only offset seven uses its second
component. When $e_{723}=14$, the certificate gives $e_{722}\ge8$.
The critical head with boundary pair $(13,5)$ leaves a cofactor of prefix
degree three, with one factor in $x_{723}$, giving $e_{722}\le7$.
Codimensions 2 through 65 pass the scalar check. For any dimension,
`codimension_of_long_span` proves that a prefix of span at least three
has $11k<m$ by applying the signed recurrence twice after the peak.
At fixed degree $d$, write $r=(d-(2(d-2)_+-m)_+)_+$, where $x_+=\max(0,x)$. The last-variable
power bounds every proper prefix degree by $r$. Its certificate only needs
offsets through $\min(D_j-D,\max(0,r-2-D))$, with $D=D_{j-1}$.
The threshold rise handles offsets through two. Every row of span at least
three satisfies $8m<25(D+5)$, so $25r\le8m$ suffices to handle every row.
[Cutoff location](../Hilbert/CutoffLocation.lean) · [Degree bands](../Width/DegreeBands.lean)
[Induction](../Ranks/ExponentPairs.lean) · [Codimension bound](../Hilbert/LongSpan.lean) · [Certificate checker](../Ranks/PairCertificate.lean) · [All-degree theorem](../Width/Width724.lean)

[RankWitness.lean](../Ranks/RankWitness.lean) reconstructs the unique standard
monomial of a given rank from its prefix Hilbert rows. A boundary tail
supplies a decoded witness even when the cofactor product is nonstandard. [WitnessObstruction.lean](../Closure/WitnessObstruction.lean) proves that a
comparison of boundary exponents excludes a later generator after any number
of equal-exponent prefix steps. Two such comparisons are certified on the
obstructed row at $m=724$. [WitnessComparison.lean](../Closure/WitnessComparison.lean)
tests the entire exponent vector, including the first-coordinate tie at $m=96$. For $m\ge5000$ the triggered rows have uniform rank certificates or satisfy an exclusion theorem.

| Result | Lean declaration |
|---|---|
| Strong stability from almost-revlex | `almostRevlex_strongly_stable` |
| Exact prefix Hilbert functions and first nonpositive signed coefficient | `prefixHilbert_computed`, `signed_of_nonempty`, `signed_at_first_empty` |
| Signed three-term recurrence (2.1) and executable positive rows | `signed_recurrence`, `hilbertRow_correct` |
| Theorem 2, exact rank, membership criterion and generator window | `rank_eq_potential`, `standard_iff_rank_windows`, `minimal_rank_window` |
| Divisor rank comparison even when the cofactor product lies in the ideal | `divisor_rank_le` |
| Generator and standard sides of the mirror threshold, equality cases and unique boundary witness | `generator_below_threshold`, `standard_above_threshold`, `generator_boundary_rank`, `standard_boundary_rank`, `unique_boundary_witness` |
| Binomial reflection and the last-variable part of Theorem 6 | `square_reflection`, `reach_last_power`, `compression_at_last` |
| Theorem 4, counting the actual envelope and controlling seeds | `square_envelope_two`, `seed_in_envelope` |
| Theorem 5, strict mirror descent and cumulative threshold rise | `mirrorIndex_succ_lt`, `threshold_rise` |
| Theorem 6, seed and compressed reset threshold bounds | `seed_threshold`, `reset_threshold` |
| Uniform width from the remaining interior defect bound | `squareMQWidth_of_defect` |
| Row propagation and width from exceptional cells | `exponentBounds_dynamics`, `width_of_exceptional_cells` |
| Finite integer certificates and all-degree width | `checkedDimensions`, `width_through_252`, `width_through_300` |
| Divisibility guard and uniform numerical test | `reach_envelope_of_divisor_rows`, `width_of_divisor_check` |
| Mixed scalar and two-exponent prefix certificates | `width_of_long_prefix_checks`, `width_of_exponent_pair_checks`, `width_724` |
| Decoded boundary witnesses and exclusions along paths | `unrankPrefix_correct`, `boundary_path_excluded`, `boundary_pairs_724` |
| T10 for every admissible degree and prefix of span at least two | `t10_of_span` |
| Section 6.2 integer comparison implies all Config II ratio inequalities | `checkT10At_sound` |
| T1-Plus(2) and exclusion of a Config II boundary path | `config_two_blocked`, `boundary_path_excluded_of_t10` |
| Width when all failed prefix degrees are excluded | `width_of_excluded_degrees`, `width_252_outside_middle` |
| Degree-specific prefix checks and cutoff location | `width_of_relevant_prefix_checks`, `cutoff_of_long_span` |
| Outer degree bands in arbitrary dimension | `width_nine_twenty_fifths`, `width_outer_degrees` |
| Arithmetic of Step 2.6 and L1.4 | `exceptional_step_orders`, `integer_chord_defect` |
| Preserving a prefix witness at equal exponent and building the witness for a boundary tail | `preserve_prefix_witness`, `tail_boundary_witness` |
| Finite lower bound at the reflected degree | `lower_count` |
| First span estimate from the recurrence | `peak_lower_of_span` |
| L1.1 dimension and parameter bounds for eligible rows | `mirror_span_regimes`, `mirror_order_parameters` |
| L1 rational subintervals and radical brackets for the three regimes | `curvature_brackets`, `rayleigh_numeric_bounds`, `small_span_base_cases` |
| C2 unit secant and L1 endpoint curvature | `smoothHeight_first_root_ratio`, `smoothHeight_endpoint_curvature` |
| L1 strict convexity from the equal-height comparison | `mirrorDisplacement_at_peak`, `mirrorDisplacement_strictConvex_of_pair_comparison` |
| Uniform width from the curvature zero test and exceptional ranks | `squareMQWidth_of_curvature_zero_and_ranks` |
| L1 on every eligible row, including the peak and the integer endpoint | `inflectionMargin_at_curvature_zero`, `mirrorDisplacement_strictConvex`, `actual_mirror_samples` |
| Rank certificates from the recorded list using the actual mirror errors | `mirrorGap_of_check`, `remainingBoundaryAlerts_chords`, `exceptionalRanks_of_recorded_scan` |
| L2 and all-degree width for every $m\ge5000$ | `exceptionalRanks_large`, `width_large` |
| Width through 512 and at 760 and 882 | `width_through_512`, `width_gap_dimensions` |
| Uniform strict width and the finite kernel certificate | `width_all`, `squareMQWidth`, `checkedPacked_513_4999` |
| Reduction to five-row checks | `squareMQWidth_of_remaining_checks` |
| Uniform width from finite scan inclusion for dimensions 101 through 4999 | `squareMQWidth_of_finite_scan` |
| Ratio recurrence, coupled comparison and peak-iteration indexing | `hilbert_ratio_recurrence`, `coupled_ratio_step`, `peak_ratio_iteration` |
| T3.1, exhaustion below 196 in the stated parameter range and all nine rational inequalities | `small_peak_coverage`, `nine_peak_inequalities` |

For a proper prefix of span at least two, the proof of (4.3) gives a strict
upper bound for $F_r(b)$ over the whole admissible range, including $r=1$,
$b=0$, and $b=D_3$. Once the head keep crosses the row height at
$2\le q\le D_2$, a successful integer comparison at $r=q-1$ excludes the
Config II path between two boundary hits with lower cofactor degrees one
and zero. The path may contain any number of equal-exponent steps.
[T10](../Ranks/OneStepBound.lean) · [Integer comparison](../Ranks/T10Certificate.lean) · [Config II](../Ranks/ConfigTwoRank.lean)

The original T10 check classifies 40 of its 49 recorded entries by a ratio
bound and nine by a gap estimate. The full grevlex comparison directly
excludes 45 of the same entries. The four survivors, in dimensions 276,
511, 760 and 882, also have integer certificates for their actual mirror
errors. A chord and an adjacent secant of the log height give
$\kappa_y-\kappa_z\le1/2$, excluding the strict trigger.
For any actual trigger, the row scan now either proves the comparison or
returns its offset and the relevant certificate fields. In dimensions 2 through
100 the kernel proves that scanning every relevant row returns exactly the
recorded entries (at 77 and 96). Both pass the full grevlex comparison. Thus
`exceptionalRanks_through_100` discharges the rank input for every long row in
that range. The sole hypothesis of `squareMQWidth_of_finite_scan` is integer scan inclusion for
$101\le m<5000$. The uniform theorem uses the packed checker throughout $513\le m<5000$.
[Trigger coverage](../Finite/Checks/RankScan.lean) · [Certified dimensions](../Finite/Checks/RankScan100.lean)
[Exact rank certificate](../Finite/Checks/AlertWitness.lean) · [Certified gaps and uniform theorem](../Finite/Checks/AlertGap.lean)

The unconditional count in [Width.lean](../Width/Width.lean) uses a direct injection.
For a fixed degree, shifting every variable one index to the right and
dropping the last variable injects the zero-slack envelope into all standard
monomials. The image omits the first variable. Removing the two earliest
factors reduces a monomial in the two-slack envelope to the zero-slack case.

From the repository root, with the project-local Lean 4.31.0 installation:

```sh
export PATH="$PWD/lean-4.31.0/bin:$PATH"
cd comb/code/lean
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env leanchecker --verbose F4Support SquareMQ
```

The root module prints axiom dependencies for the main results. The reachability bound applies to the combinatorial closure. Under the pair-selection and row-support conditions, `roundColumns_subset_reachable` places each preprocessed F4 column in that closure.
