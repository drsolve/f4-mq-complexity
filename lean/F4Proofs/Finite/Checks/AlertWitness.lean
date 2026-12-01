import F4Proofs.Finite.Checks.AlertCertificate
import F4Proofs.Closure.WitnessComparison

namespace F4Support.SquareMQ

/-- The Config II boundary degrees and cofactor sizes of a recorded alert. -/
def checkAlertBoundary (a : T10Alert) : Bool :=
  let D := (hilbertRow a.m (a.k+1)).length-1
  checkBoundaryPair (a.m-1) (a.m-a.k-1) (D+(a.A-2)) (D+(a.A-1)) 0 1

def remainingBoundaryAlerts : List T10Alert :=
  recordedAlerts.filter (fun a => !checkAlertBoundary a)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Exactly four of the 49 listed alerts survive the exact grevlex test. -/
theorem remainingBoundaryAlerts_eq : remainingBoundaryAlerts =
    [⟨276,2,3,116,113⟩, ⟨511,3,3,219,216⟩, ⟨760,4,3,330,326⟩, ⟨882,4,3,386,383⟩] := by
  let failed (a : T10Alert) := [276,511,760,882].contains a.m
  have atIndex (i : ℕ) (hi : i < 49) :
      let a := recordedAlerts[i]?.getD ⟨0,0,0,0,0⟩
      (!checkAlertBoundary a) = failed a := by
    interval_cases i <;> decide +kernel
  calc
    remainingBoundaryAlerts = recordedAlerts.filter failed := by
      apply List.filter_congr
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
      simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using atIndex i hi
    _ = _ := by decide +kernel

set_option maxRecDepth 8192 in
/-- Each surviving entry passes the rational gap check already used for
    the alert list. Exhaustiveness of the input list is a separate question. -/
theorem remainingBoundaryAlerts_gap :
    remainingBoundaryAlerts.all (fun a => verifyAlert a == .gapCheck) = true := by
  rw [remainingBoundaryAlerts_eq]
  decide +kernel

theorem recorded_alert_covered {a : T10Alert} (ha : a ∈ recordedAlerts) :
    checkAlertBoundary a = true ∨ verifyAlert a = .gapCheck := by
  by_cases hit : checkAlertBoundary a = true
  · exact Or.inl hit
  · have mem : a ∈ remainingBoundaryAlerts := List.mem_filter.mpr ⟨ha, by simp [hit]⟩
    exact Or.inr (beq_iff_eq.mp (List.all_eq_true.mp remainingBoundaryAlerts_gap a mem))

end F4Support.SquareMQ
