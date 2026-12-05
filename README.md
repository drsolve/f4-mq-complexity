# F4 complexity for quadratic systems

This repository provides the F4 matrix-cost estimator and Lean proofs accompanying [*On the Complexity of the F4 Algorithm for MQ Systems*](https://eprint.iacr.org/2026/3150). The estimator implements the paper’s cost models for multivariate quadratic systems.

## Estimate a parameter set

Run the estimator with Python 3 from the repository root. It requires only the standard library. The four positional arguments, in order, are:

1. `n0`: number of variables.
2. `s0`: number of quadratic equations.
3. `q`: finite field order.
4. `omega`: matrix multiplication exponent.

```sh
python3 f4_estimate.py n0 s0 q omega
```

For example, the uov-Ip parameters have 119 variables and 45 equations over $\mathbb F_{256}$. Using `omega=2.81`, run:

```sh
python3 f4_estimate.py 119 45 256 2.81
```

The Thomae–Wolf reduction gives a square core of 44 equations in 44 variables over $\mathbb F_{256}$. With no outer guesses, the estimator gives the following costs for homogeneous learning and affine replay under the paper’s model assumptions.

| Matrix cost (base-two logarithm) | F4 (Lower) | F4 (Upper) |
| --- | ---: | ---: |
| Field operations | 119.6740 | 128.9648 |
| Gate equivalents | 126.7614 | 136.0523 |

Lower and Upper evaluate the same route and guess count with lower and upper bounds on the number of matrix columns. The gate conversion for this field is 136 gate equivalents per field operation.

For a paper parameter set, `--paper-only` selects the route reported in the application tables. Omit the flag to compare the implemented routes, including candidate variable partitions with F4 for every auxiliary and terminal solve. To apply generic slicing to dimensions that match a named parameter set, pass `--generic`.

## Detailed matrix budgets

Use `-v LEVEL` (or `--verbosity LEVEL`) to control the output:

| Level | Output |
| --- | --- |
| `0` | Final Upper estimate in field operations, with gate equivalents in parentheses |
| `1` (default) | Cost summary by method |
| `2` | Peak matrix dimensions and dense storage, plus per-batch dimensions |
| `3` | Also include per-batch costs and call multiplicities |

```sh
python3 f4_estimate.py 119 45 256 2.81 --paper-only -v 3
```

`Square F4 (learn + replay)` includes homogeneous learning and affine replay.
When a square core is used, `Direct affine F4` gives a comparison without
learning or outer guesses; it does not change the selected route.

Details use the lowest-Upper route, or the paper’s selected route with
`--paper-only`, and include the direct affine comparison when available. Dimensions and costs are base-two logarithms; degrees are
ordinary integers. Batch costs sum to the Upper estimate.

Matrix dimensions are model estimates. Dense storage counts coefficient bits
and differs from the paper’s sparse storage estimate. Peaks assume sequential
calls and exclude phases reported as aggregate pools.

## Check the Lean proofs

The project pins Lean and Mathlib to v4.31.0. With Elan installed, run

```sh
cd lean
lake exe cache get
lake build
```

The [Lean proofs workflow](.github/workflows/lean.yml) builds `F4Proofs`,
`F4Support` and `SquareMQ` on pushes and pull requests that change Lean
sources, the toolchain, Lake configuration, the dependency lockfile, or the
workflow itself. It uses the pinned toolchain, downloads the Mathlib cache,
and reuses GitHub build caches. It can also be run manually from the
repository's Actions tab. Python-only changes do not trigger this workflow.

The main entry point is [F4Proofs.lean](lean/F4Proofs.lean). The following files give starting points for individual results.

| Result | Lean source |
| --- | --- |
| Uniform column bound and exponential growth of peak reachability | [Uniform width](lean/F4Proofs/Width/UniformWidth.lean) · [Peak rate](lean/F4Proofs/Width/PeakRate.lean) |
| Affine replay of a recorded homogeneous run and its matrix cost | [Priced replay](lean/F4Proofs/Affine/SquarePricedTrace.lean) |
| Degree falls and returning batches with one extra equation | [One-extra-equation returns](lean/F4Proofs/Affine/OneExtraReturns.lean) |
| Conditional field-operation bound underlying the uov-Ip estimate | [44-variable cost certificate](lean/F4Proofs/Affine/SquarePrice44Rounding.lean) |

For uov-Ip, `squareModel44_log_bounds` places the base-two logarithm of the model cost between 128.964 and 128.965. Under the replay hypotheses, `quadratic_trace_price_128965` gives a compatible trace with matrix cost below $2^{128.965}$ field operations.
