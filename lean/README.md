# Lean proofs

Lean and Mathlib are pinned to **v4.31.0**. With dependencies available:

```sh
lake update
lake exe cache get
lake build
```

All proof sources are under [F4Proofs](F4Proofs). Use `import F4Proofs` for the complete collection. The existing `F4Support` and `SquareMQ` entry points select their original proof families. Individual files use their new module paths, for example `import F4Proofs.Affine.AffineReturnTrace`.

| Folder | Contents |
|---|---|
| Foundations, Algorithm | Monomials and counting, pair selection, row support, block elimination |
| Homogeneous, Affine | Homogeneous degree completion, first fall, affine return batches and complexity bounds |
| Staircase, Hilbert | Almost-revlex staircases, reachability, prefix compression and Hilbert rows |
| Closure, Mirror, Ranks | Witness induction, mirror interpolation and curvature, exceptional rank inequalities |
| Width, Overdetermined | Square width theorems and their overdetermined analogues |
| Finite/Checks, Finite/Ranges, Finite/Packed | Checkers, small dimension ranges and packed dimension certificates |
| Overview, Audit | Family entry points and axiom audits |

The [Square MQ proof guide](F4Proofs/Overview/SquareWidth.md) maps Conjecture 20 to the individual modules. Build this family with `lake build SquareMQ`.

An existing built Mathlib checkout also supports an offline build:

```sh
python build.py --mathlib /path/to/mathlib4
```

| Module | Correspondence with the paper |
|---|---|
| `Monomials`, `Counts` | Grevlex, tail truncation, exact fibres, rank descent, generator count |
| `Pairs`, `PairOrder` | Type-one pairs; the later endpoint under degree/grevlex insertion order |
| `Rows` | Generator-wise pair sum and its uniform bound, using local equal-lcm deduplication |
| `Support` | Preprocessing containment, weighted fibres, and generator-dependent seed segments |
| `Lefschetz` | Standard-set reflection from shift preservation and equal dimensions; uniform and descending column envelopes from common powers |
| `BlockElimination` | Schur elimination, inverse row operation and equality of row spaces, including dependent pair rows |
| `Audit` | Kernel dependency audit for the main results |

The algebraic inputs are explicit hypotheses: strong stability and the abstract chain-filter interface for pairs, specialised-degree/common-power bounds, Lefschetz shift preservation, and invertibility of the reducer pivot block. Connecting the concrete F4 update to this interface, polynomial genericity, derivation of the Lefschetz inputs from multiplication maps, and asymptotic operation counts remain manuscript proofs. The combinatorial and matrix results in the table above use only standard Lean axioms. The separate finite computation for the 45-variable square slice before Thomae–Wolf reduction has its trust dependencies documented below.

### Homogeneous learning and square affine replay

For affine quadrics with regular quadratic highest parts, `highest_forms_ideal` proves that the highest forms of the affine ideal generate the homogeneous input ideal. For a degree-compatible order, `regular_initial_heads` identifies the leading monomials on both sides. [Highest forms](F4Proofs/Affine/RegularHighestParts.lean) · [Leading monomials](F4Proofs/Affine/SquareReplay.lean)

At a homogeneous queue boundary, `square_batch_replay` transfers a row rank profile of the projected targets to the same original affine target indices. Pruning the reducer list from the selected supports preserves each selected residual. Those residuals are independent and span the full affine residual space of the batch. Lower-degree completion and regularity supply the injectivity of projection on cleared rows. [Single-batch replay](F4Proofs/Affine/SquareReplay.lean)

`symbolicBatch` constructs the triangular reducer list from the stored polynomials and the seed supports using the earliest divisor at each recursively present column. `project_halfRow` preserves the recorded monomial multiplier. For the same ordered list of retained targets, `batch_echelon` proves that the degree projection of each extracted affine row equals its homogeneous counterpart. [Symbolic rows](F4Proofs/Affine/SquareReplayBatch.lean) · [Echelon extraction](F4Proofs/Affine/SquareReplayEchelon.lean)

`independent_reducers` identifies the independently generated homogeneous reducer list with the projected affine list, in descending pivot order. `profile_basis` proves that the original targets recorded during homogeneous insertion are independent and span all candidate residuals. `Learned.count_minimal` counts the new degree-specific minimal generators. Above the input degree, `Learned.count_generators` proves that this is the entire minimal-generator slice. [Preprocessing projection](F4Proofs/Affine/SquareReplayProjection.lean) · [Rank profile](F4Proofs/Affine/SquareReplayProfile.lean)

For regular quadratic highest parts and a degree-compatible order, `square_replay_complete` starts at the ordinary input echelon and lifts any finite recorded homogeneous run. It preserves the ordered highest parts of stored rows, the pending queue and the processed pairs. At an empty queue every nonzero affine ideal element has a stored leading-monomial divisor. The homogeneous matrix interface specifies its ordinary Schur output and original candidate pairs. [Trace](F4Proofs/Affine/SquareReplayTrace.lean) · [Input and completion](F4Proofs/Affine/SquareReplayCompletion.lean)

### Sparse updates on a square affine half-row

For the half-row `X i * f`, `halfRow_updates_le` bounds the number of coefficient updates in a pivot sweep by the total support size of reducers satisfying that half-row's prefix caps. The proof uses the earliest divisor in a degree-complete ordered opening and allows standard tails of lower degree. [Sparse row proof](F4Proofs/Affine/SparseRowBudget.lean)

`class_reducer_mass` bounds the support contributed at one prefix height by heads of a fixed degree and largest variable. It accounts for the entering cap, the rank of each head within the class, and multiplication by the cofactor. The general form `class_reducer_mass_at` accepts the allowed support degrees, including just the head degree for homogeneous rows. [Head class proof](F4Proofs/Affine/SparseHeadCount.lean)

`extracted_rowTerm` derives the allowed tails of an emitted row from symbolic pivot clearing and earlier degree completion. `matrix_column_path` covers both selected pair halves and all recursively generated columns. Under the square staircase and its mirror and exceptional rank hypotheses, `path_caps` proves the entering-height limits, including the exceptional extra unit, and the last-variable endpoint after strict affine degree drops. [Extracted tails](F4Proofs/Affine/SquareReplayTails.lean) · [Affine prefix geometry](F4Proofs/Affine/SparsePrefixGeometry.lean)

`quadratic_batch_opening` recovers the first divisor and the variable multiplier of each selected pair from the actual queue. `selected_sparse_budget` bounds reducer support by the opening prefix sum and the updates of a retained group by its largest allowed weights with multiplicities. The width recurrence also reserves the standard columns and the current minimal generators when bounding the reducer block. [Queue opening](F4Proofs/Affine/SquareReplayOpening.lean) · [Sparse updates](F4Proofs/Affine/SquareBatchBudget.lean) · [Matrix dimensions](F4Proofs/Affine/SquareStageDimensions.lean)

`quadratic_trace_price_45` starts from 45 quadratic equations, regular highest parts, a graded grevlex order, a square almost-revlex staircase and a finite recorded homogeneous run. It constructs a compatible affine replay and bounds their combined matrix price at `ω = 281/100`, including both input eliminations. Learning uses every selected edge. Replay charges the original retained targets in order and only assembles the pruned reducer list. For this unreduced square slice with zero extra guesses, `squareModel45_log_bounds` proves that the base-two logarithm lies strictly between 131.979 and 131.980. The trace bound `quadratic_trace_price_13198` is strictly below $2^{131.98}$. [Recorded batches](F4Proofs/Affine/SquareRecordedPrice.lean) · [Paired trace](F4Proofs/Affine/SquarePricedTrace.lean) · [45-variable theorem](F4Proofs/Affine/SquarePrice45.lean)

The executable recurrence is proved equal to the abstract matrix price for any square staircase. For 45 variables, `budgets_agree` checks all eight integer fields against the Python table for both stages at degrees 3 through 47. This one bulk equality uses `native_decide` and trusts Lean’s compiler. The integer root enclosures and the final endpoint inequalities use `decide +kernel`. The application generator is `code/certificates/square_price45.py`. [Degree formula](F4Proofs/Affine/SquareBudgetFormula.lean) · [Finite checks](F4Proofs/Affine/SquarePrice45Checks.lean) · [Rounded trace bound](F4Proofs/Affine/SquarePrice45Rounding.lean)

### Affine returns with one extra equation

For a homogenized square almost-revlex staircase with the quadratic CI Hilbert function, `OpeningMatrix.returns_of_square_odd` proves the full return sequence in odd dimension `n = r + 1`. In even dimension `n = 2D`, `OpeningMatrix.returns_of_square` requires the single equality `KernelGenerated F D`: the variable multiples of the kernel in degree `D` span the kernel in degree `D + 1`. Both entry points take the same homogeneous run, first-fall matrix and order data as `returns_from_input_echelon`. [Return theorems](F4Proofs/Affine/OneExtraReturns.lean)

The standard monomials form a basis of the actual bounded certificate quotient in each degree. Counting the basis yields the Hilbert function, and square staircase reflection identifies symmetric-degree multiplication with a bijection of bases. When two consecutive degree lifts are surjective, linear extension from monomials through one higher degree proves kernel generation for quadratic input. This covers every required layer except the even central one. [Basis and reflection](F4Proofs/Affine/SquarePiece.lean) · [Kernel generation](F4Proofs/Affine/KernelGeneration.lean)

[`ReturnHypotheses`](F4Proofs/Affine/AffineReturnSequence.lean) states the quadratic CI Hilbert dimensions, the symmetric-degree multiplication isomorphisms and the generation of successive kernels by the variables. The graded pieces use polynomials modulo bounded-degree input certificates. Under these hypotheses Lean proves the first certificate fall, the successive class ranks and the minimum input certificate degree of the constant. [Certificate definitions](F4Proofs/Affine/AffineCertificates.lean)

The [insertion proofs](F4Proofs/Affine/AffineReturnPairs.lean) count the selected pairs after a complete standard layer. [ReturnQueue](F4Proofs/Affine/ReturnQueue.lean) identifies the selected set with the pairs created at the successive insertion prefixes and proves coverage of every active variable multiple. The [homogenization proofs](F4Proofs/Affine/AffineHomogenization.lean) transport pair updates, symbolic preprocessing and row pivots until the first head involving the homogenizing variable. The [matrix trace theorem](F4Proofs/Affine/AffineReturnTrace.lean) propagates class ranks from an initialized opening through certified Schur reductions and echelon row spaces.

With a square almost-revlex staircase for the full homogenized initial ideal, [reflection](F4Proofs/Affine/AffineFirstFall.lean) identifies all first-fall heads involving the last variable and gives the symmetric multiplications on standard bases. The [highest-part comparison](F4Proofs/Affine/AffineReturnBounds.lean) relates the return counts to the one-extra Hilbert row and the homogeneous reachability bound.

[HomogeneousRows](F4Proofs/Homogeneous/HomogeneousRows.lean) identifies the full Macaulay row space in a fixed degree with the homogeneous ideal slice. It also proves that a lower polynomial representation persists when generators are adjoined and the representation is multiplied by a monomial. [DegreeCompletion](F4Proofs/Homogeneous/DegreeCompletion.lean) proves that insertion and batch processing preserve critical-pair connectivity at each common multiple. When the pending queue lies above the degree and the processed differences have lower representations at its multiples, every leading column in the span of the monic multiples has a current head divisor. An echelon lemma supplies the lower representation at a selected pair's own column. [AffineReturnSchur](F4Proofs/Affine/AffineReturnSchur.lean) constructs a return step from decoded matrix blocks, reducer certificates and the echelon span of the residual block.

[SymbolicBatch](F4Proofs/Homogeneous/SymbolicBatch.lean) constructs the matrix input space from the selected polynomial halves and the earliest reducer at every recursively present column. [BatchReduction](F4Proofs/Homogeneous/BatchReduction.lean) replaces old echelon pivots by these preprocessing multiples and proves the lower representation for each selected pair. [BatchTrace](F4Proofs/Homogeneous/BatchTrace.lean) preserves these representations, the queue criterion and the input ideal along finite degree-ordered runs. [IdealCompletion](F4Proofs/Homogeneous/IdealCompletion.lean) proves completion of selected and skipped degrees and identifies the new minimal heads. The matrix interface uses the ordinary echelon specification of distinct normalized pivots and equality with the input row space.

[FirstFallBatch](F4Proofs/Affine/FirstFallBatch.lean) identifies the last-variable pivots of the homogeneous first-fall matrix under the square staircase assumptions. [OpeningCertificates](F4Proofs/Affine/OpeningCertificates.lean) specializes the retained polynomials at the last variable equal to one. [CertificateLift](F4Proofs/Affine/CertificateLift.lean) proves the converse certificate lift in every homogeneous degree. [OpeningIndependence](F4Proofs/Affine/OpeningIndependence.lean) derives independence of the specialized new minimal pivots modulo the preceding certificate space. [OpeningKernel](F4Proofs/Affine/OpeningKernel.lean) proves the reverse kernel inclusion by leading-term reduction. [FirstKernel](F4Proofs/Affine/FirstKernel.lean) applies these results to the actual extracted degree drops from a homogeneous first-fall matrix. Under the graded return hypotheses and the grevlex last-variable comparison, it proves that the predicted degree is pending at the pre-fall queue boundary, the classes span the opening kernel, and the list length is the stated Hilbert difference. These kernel and count results do not require a square almost-revlex staircase. The transfer to affine storage under the square staircase assumption is described below.

[ReturnTable](F4Proofs/Affine/ReturnTable.lean) builds a single return matrix from stored polynomials and the variable multiples of the active rows. It computes the recursively present columns and earliest divisors, partitions the columns, and proves invertibility of the reducer block. [ReturnHalves](F4Proofs/Affine/ReturnHalves.lean) identifies both polynomial halves of a retained variable-lcm pair when its insertion prefix is preserved. [ReturnMatrixRows](F4Proofs/Affine/ReturnMatrixRows.lean) proves that preprocessing the two halves gives exactly the polynomial rows used by the Schur construction when the selected pairs cover the active variable multiples.

[ReturnPropagation](F4Proofs/Affine/ReturnPropagation.lean) proves that one such matrix carries the preceding kernel to the next one. Given the pre-fall queue boundary, stored certificate bounds, two covered degrees and a monic echelon basis of the decoded Schur space, it derives the rank, the ordinary degree and the minimum certificate degree of every nonzero output combination. The standard-slice filling lemma uses the Hilbert count and coverage of the minimal generators.

[ReturnEchelon](F4Proofs/Affine/ReturnEchelon.lean) performs forward elimination on decoded Schur rows and proves that the nonzero output spans the residual space and has strictly descending monic heads. [ReturnStorage](F4Proofs/Affine/ReturnStorage.lean) appends these rows, preserving the certificate witnesses of earlier rows and establishing the degree coverage for the next return. [ReturnDescent](F4Proofs/Affine/ReturnDescent.lean) iterates this update and proves the rank and minimum certificate degree at each layer, including the final singleton list containing the unit polynomial.

The theorem `OpeningMatrix.returns_from_input_echelon` starts from the specialized input echelon and constructs an affine trace through the first unit. It takes a homogeneous run and first-fall matrix, compatible grevlex orders, the graded return hypotheses and a square almost-revlex staircase for the homogenized initial ideal. The initial affine rows span the supplied quadrics. Each pre-fall batch preserves the selected degree. The opening echelon is read in descending pivot order, so its free heads enter storage before the degree drops. Its updated queue starts the return trace. [Input-to-unit theorem](F4Proofs/Affine/OneExtraReturns.lean) · [Prefix and matrix updates](F4Proofs/Affine/OpeningPrefix.lean) · [Opening pivot order](F4Proofs/Affine/OpeningOrder.lean)

For `n = r + 1` and `D = n / 2` with natural-number division, the opening degree is `n - D + 1`. Each return from layer `e` selects all minimum-lcm pairs at degree `e + 1`, with cardinality `r * layer n e`. The edge-indexed Schur matrix has rank `layer n (e - 1)` and the new heads fill the standard slice of the restricted initial ideal in degree `e - 1`. The degree-two batch produces the first unit at return number `D`, with minimum certificate degree `n + 1`. Any enumeration of the selected edges is allowed. For a fixed enumeration, every return trace from the same opening that stops at the first unit has these counts. [Edge-indexed matrices](F4Proofs/Affine/EdgeResidual.lean) · [Per-batch conclusions](F4Proofs/Affine/ScheduledReturns.lean) · [Uniqueness through the first unit](F4Proofs/Affine/ReturnRun.lean)

Deriving the algebraic premises on the paper's nonempty Zariski open set in arbitrary characteristic, and deriving the initialization without the square staircase hypothesis, remain outside this theorem.
