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

The default uses automatic Thomae–Wolf reduction where applicable and compares
Square, Hybrid and Shared-trace F4. Optional reductions and explicit configurations:

| Option | Behavior | Reference |
| --- | --- | --- |
| `--guesses K` | Fix the core guess count | Bettale et al., [JMC 2009](https://doi.org/10.1515/JMC.2009.009) |
| `--hashimoto A` / `--hashimoto auto` | Use reduction A, or also search admissible Hashimoto cores | Hashimoto, [JSIAM Letters 2023](https://doi.org/10.14495/jsiaml.15.53) |
| `--partition A0,A1,... --linearizations B0,B1,...` | Price the specified partition only; omitted linearizations are zero | Asanuma et al., [ePrint 2026/1054](https://eprint.iacr.org/2026/1054) |
| `--shared-trace` | Use one-guess shared traces on the core or specified partition terminal | Kouba, Neiger and Safey El Din, [arXiv 2026](https://arxiv.org/abs/2603.16378v1) |

Hashimoto costs include auxiliary solves. The candidate search is not exhaustive;
all costs measure F4 matrix work.

## Paper results

```sh
python3 f4_estimate.py --list-paper
python3 f4_estimate.py --check-paper          # all cases
python3 f4_estimate.py --check-paper 1 2      # selected IDs
```

Checks compare F4 Lower, Upper and outer guesses at `omega=2.81` with the
paper’s main tables, using the paper’s routes. A mismatch returns exit status 1.

F4 Upper is $\log_2$ field operations, with $\log_2$ gate equivalents in parentheses.
Settings below follow the positional arguments.
Thomae–Wolf reduction is applied automatically where applicable.
`--check-paper` preserves the paper's configurations, including its dominant-core
cost convention for Hashimoto; general estimates also charge auxiliary solves.

| ID | Instance | n0 | s0 | q | F4 Upper | Settings |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| 1 | uov-Ip | 119 | 45 | 256 | 128.9648 (136.05) | `--guesses 0` |
| 2 | uov-Is | 160 | 64 | 16 | 169.6565 (174.83) | `--guesses 12` |
| 3 | uov-III | 193 | 72 | 256 | 208.7623 (215.85) | `--shared-trace` |
| 4 | uov-V | 259 | 96 | 256 | 277.7722 (284.86) | `--shared-trace` |
| 5 | QR-UOV I | 210 | 54 | 127 | 149.6018 (156.31) | `--hashimoto 3 --guesses 0` |
| 6 | QR-UOV III | 306 | 78 | 127 | 219.6851 (226.39) | `--hashimoto 3 --shared-trace` |
| 7 | QR-UOV V | 411 | 105 | 127 | 296.8770 (303.59) | `--partition 101,3 --shared-trace` |
| 8 | MQOM I | 64 | 64 | 16 | 171.9519 (177.12) | `--guesses 17` |
| 9 | MQOM III | 96 | 96 | 16 | 251.9187 (257.09) | `--guesses 21` |
| 10 | MQOM V | 128 | 128 | 16 | 331.1137 (336.28) | `--guesses 30` |
| 11 | MAYO1 | 880 | 80 | 16 | 147.1587 (152.33) | `--partition 19,12,8,6,2 --linearizations 16,10,6,5` |
| 12 | MAYO3 | 1298 | 108 | 16 | 218.0490 (223.22) | `--partition 23,14,9,8,2,1 --linearizations 21,13,8,7,1` |
| 13 | MAYO5 | 1848 | 142 | 16 | 317.4020 (322.57) | `--partition 88,18 --linearizations 2` |
| 14 | SNOVA I-B | 744 | 96 | 16 | 225.3170 (230.49) | `--partition 62,10 --linearizations 1` |
| 15 | SNOVA III-B | 1032 | 120 | 16 | 284.1259 (289.30) | `--partition 86,10 --linearizations 1` |
| 16 | SNOVA V-B | 1350 | 150 | 16 | 358.0429 (363.21) | `--partition 105,10 --linearizations 1` |

## Detailed matrix budgets

Use `-v LEVEL` (or `--verbosity LEVEL`) to control the output:

| Level | Output |
| --- | --- |
| `0` | Final Upper estimate in field operations, with gate equivalents in parentheses |
| `1` (default) | Cost summary by method |
| `2` | Peak matrix dimensions and dense storage, plus per-batch dimensions |
| `3` | Also include per-batch costs and call multiplicities |

```sh
python3 f4_estimate.py --check-paper 1 -v 3
```

`Square F4 (learn + replay)` includes homogeneous learning and affine replay.
When a square core is used, `Direct affine F4` gives a comparison without
learning or outer guesses; it does not change the selected route.

Dimensions and costs in detailed output are base-two logarithms; degrees are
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
`F4Support` and `SquareMQ` on pushes and pull requests that change any file
under `lean/` or the workflow itself. It uses the pinned toolchain, downloads the Mathlib cache,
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
