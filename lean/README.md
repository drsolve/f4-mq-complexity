# Lean proofs

Formal proofs accompanying [*On the Complexity of the F4 Algorithm for MQ Systems*](https://eprint.iacr.org/2026/3150).
Lean and Mathlib are pinned to **v4.31.0**.

## Build

With Elan installed, run from this directory:

```sh
lake exe cache get
lake build
```

This builds `F4Proofs`, `F4Support` and `SquareMQ`. Use `import F4Proofs`
for the complete collection, or import individual modules.
The [CI workflow](../.github/workflows/lean.yml) runs the same library build
when any file under `lean/` or the workflow itself changes.

For an offline build with an existing built Mathlib checkout:

```sh
python3 build.py --mathlib /path/to/mathlib4
```

## Main proof entry points

| Result | Source |
| --- | --- |
| Selected pairs and row counts | [Rows](F4Proofs/Algorithm/Rows.lean) |
| Column bounds and peak reachability | [Uniform width](F4Proofs/Width/UniformWidth.lean) · [Peak rate](F4Proofs/Width/PeakRate.lean) |
| Homogeneous degree completion | [Ideal completion](F4Proofs/Homogeneous/IdealCompletion.lean) |
| Homogeneous learning and affine replay | [Replay completion](F4Proofs/Affine/SquareReplayCompletion.lean) · [Priced trace](F4Proofs/Affine/SquarePricedTrace.lean) |
| Sparse updates and matrix dimensions | [Batch budget](F4Proofs/Affine/SquareBatchBudget.lean) · [Stage dimensions](F4Proofs/Affine/SquareStageDimensions.lean) |
| Returns with one extra equation | [Return theorems](F4Proofs/Affine/OneExtraReturns.lean) |
| uov-Ip: 44-variable matrix cost | [Cost certificate](F4Proofs/Affine/SquarePrice44Rounding.lean) |

The [square-width guide](F4Proofs/Overview/SquareWidth.md) gives a more detailed module map.

## Scope and finite certificates

The theorems state their algebraic and algorithmic hypotheses explicitly,
including regular highest parts, staircase and prefix conditions, and the
specified matrix interfaces. Genericity arguments and asymptotic operation
counts also rely on manuscript proofs.

For the 44-variable uov-Ip core at `ω = 2.81`, `squareModel44_log_bounds`
places the model cost between `2^128.964` and `2^128.965` field operations.
Under the replay hypotheses, `quadratic_trace_price_128965` bounds the
combined learning and replay cost by `2^128.965`.
The [45-variable certificate](F4Proofs/Affine/SquarePrice45Rounding.lean)
covers the square slice before the Thomae–Wolf reduction.

In the [44-variable](F4Proofs/Affine/SquarePrice44Checks.lean) and
[45-variable](F4Proofs/Affine/SquarePrice45Checks.lean) certificates,
`budgets_agree` uses `native_decide` to check the integer budget tables,
so this step also trusts Lean’s compiler. Root enclosures and endpoint
inequalities use `decide +kernel`.
