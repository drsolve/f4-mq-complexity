import F4Proofs.Finite.Checks.FiniteRows

open F4Support.SquareMQ

/-- Run the same Boolean checker used by the kernel certificates. The optional
arguments are inclusive dimension bounds within the finite scan interval. -/
def main (args : List String) : IO Unit := do
  let (lo, hi) ← match args with
    | [] => pure (101, 4999)
    | [l, h] =>
      let some lo := l.toNat? | throw (IO.userError "expected a natural lower bound")
      let some hi := h.toNat? | throw (IO.userError "expected a natural upper bound")
      pure (lo, hi)
    | _ => throw (IO.userError "expected zero arguments or two inclusive bounds")
  unless 101 ≤ lo && lo ≤ hi && hi ≤ 4999 do
    throw (IO.userError "bounds must satisfy 101 ≤ lo ≤ hi ≤ 4999")
  for m in [lo:hi+1] do
    unless checkFiniteRanks m do
      throw (IO.userError s!"unrecorded failure in dimension {m}")
    if m % 100 == 0 || m == hi then
      IO.println s!"checked dimensions {lo} through {m}"
      (← IO.getStdout).flush
