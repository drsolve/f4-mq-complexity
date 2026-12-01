import F4Proofs.Staircase.Staircase

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

variable {m : ℕ}

/-- Multiplication by a variable on exponent vectors. -/
def timesVar (k : Fin m) (v : Mono m) : Mono m :=
  fun i => v i + if i = k then 1 else 0

/-- Lemma 2.0(1). Multiplying a standard prefix by its last variable
    can enter the ideal only at a minimal generator. -/
theorem minimal_of_times_last_mem {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {v : Mono m} (hl : inLevel (k.val+1) v) (hv : v ∉ J)
    (hin : timesVar k v ∈ J) : Minimal J (timesVar k v) := by
  refine ⟨hin, ?_⟩
  intro g hg hle
  have hnot : ¬ g ≤ v := fun h => hv (hJ.1 g hg v h)
  have hk : g k = v k + 1 := by
    have hb := hle k
    simp [timesVar] at hb
    by_cases small : g k ≤ v k
    · exfalso
      apply hnot
      intro i
      by_cases he : i = k
      · exact he ▸ small
      · simpa [timesVar, he] using hle i
    · omega
  funext i
  by_cases h : i = k
  · subst i; simpa [timesVar] using hk
  · simp only [timesVar, if_neg h, Nat.add_zero]
    have hgi : g i ≤ v i := by simpa [timesVar, h] using hle i
    by_contra! ne
    have hik : i < k := by
      by_contra! hki
      have hval : k.val + 1 ≤ i.val := by omega
      have := hl i hval
      omega
    have hi := almostRevlex_strongly_stable hJ.1 hJ.2.1 hg hik
      (show 0 < g k by omega)
    apply hv (hJ.1 _ hi v _)
    intro j
    by_cases hj : j = k
    · subst j; simp [move, hk]
    · by_cases hji : j = i
      · subst j; simp [move, h]; omega
      · simpa [move, hj, hji, timesVar] using hle j

/-- On the standard prefix, all predecessors of a surviving last-variable
    multiple survive multiplication as well (the forward part of Lemma 2.0(2)). -/
theorem times_last_preserves_predecessors {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {v w : Mono m} (hw : w ∉ J) (hl : inLevel (k.val+1) w)
    (hs : timesVar k v ∉ J) (hd : w.deg = v.deg) (hlt : dlt w v) :
    timesVar k w ∉ J := by
  intro hin
  apply hs
  apply hJ.2.1 _ (minimal_of_times_last_mem hJ hl hw hin) (timesVar k v)
  · exact (F4Support.deg_add_single v k 1).trans ((congrArg (· + 1) hd.symm).trans (F4Support.deg_add_single w k 1).symm)
  · let x : Mono m := fun i => if i = k then 1 else 0
    change dlt (w + x) (v + x)
    exact (dlt_add_iff).2 hlt

end F4Support.SquareMQ
