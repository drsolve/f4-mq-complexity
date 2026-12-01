import F4Proofs.Hilbert.HilbertRows
import Mathlib.Data.Rat.Defs

namespace F4Support.SquareMQ

/-- The previous and current Jacobi determinants and their derivatives in t. -/
private structure JacobiPair where
  prev : ℚ
  cur : ℚ
  prevDeriv : ℚ
  curDeriv : ℚ

private def jacobiPair (N : ℕ) (x : ℚ) : ℕ → JacobiPair
  | 0 => ⟨0, 1, 0, 0⟩
  | i+1 =>
      let a := jacobiPair N x i
      let off : ℚ := (i:ℚ)*(N+1-i)/4
      ⟨a.cur, x*a.cur-off*a.prev, a.curDeriv, x*a.curDeriv-a.cur-off*a.prevDeriv⟩

/-- The finite rational expression for G' at n-1/2 in T3.1. -/
def peakCertificate (m k n : ℕ) : Bool := Id.run do
  let K := k+1
  let N := m+K
  let t : ℚ := n-1/2
  let a := jacobiPair N ((N:ℚ)/2-t) K
  let harmonic := ((List.range (N+1-2*n)).map (fun i => 1 / (t+1+i))).sum
  return decide (2*n ≤ N+1 ∧ 0 < a.cur ∧ 1/12 < a.curDeriv/a.cur + harmonic)

def exceptionalPeaks : List (ℕ × ℕ × ℕ) :=
  [(14,1,4), (16,1,5), (18,1,6), (19,2,6), (20,1,7),
   (21,2,6), (22,1,8), (23,1,8), (24,3,7)]

theorem nine_peak_inequalities : exceptionalPeaks.all
    (fun (m,k,n) => peakCertificate m k n) = true := by decide +kernel

private def exceptionalAt (m : ℕ) : List (ℕ × ℕ × ℕ) := do
  let k ← List.range (m/7+1)
  guard (1 ≤ k ∧ (m < 24 ∨ m < 7*(k+1)))
  let len := (hilbertRow m k).length
  let nextLen := (hilbertRow m (k+1)).length
  guard (nextLen+2 ≤ len)
  return (m,k,(hilbertRow m (k+2)).length-1)

/-- Exhaustion of the small exceptional orders in T3.1 using the verified
    Hilbert-row algorithm. The reductions use Lean's kernel arithmetic. -/
theorem small_peak_coverage :
    ((List.range' 2 194).flatMap exceptionalAt) = exceptionalPeaks := by
  set_option maxRecDepth 8192 in
  decide +kernel

end F4Support.SquareMQ
