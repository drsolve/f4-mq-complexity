import F4Proofs.Staircase.Staircase
import F4Proofs.Staircase.Envelope

namespace F4Support.SquareMQ

open Mono Finset
open scoped Classical

variable {m : ℕ}

/-- Send x_i to x_(i+1) and delete all occurrences of the last variable. -/
def shift (v : Mono (m+1)) : Mono (m+1) := Fin.cons 0 (fun i => v i.castSucc)

private theorem shift_degree (v : Mono (m+1)) :
    (shift v).deg + v (Fin.last m) = v.deg := by
  change (∑ i, shift v i) + v (Fin.last m) = ∑ i, v i
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc v]
  simp [shift]

private theorem shift_prefix (v : Mono (m+1)) (i : Fin (m+1)) :
    prefixDegree (shift v) (i.val+1) = prefixDegree v i.val := by
  have hdeg := shift_degree v
  have hs : v.suffix i.val = (shift v).suffix (i.val+1) + v (Fin.last m) := by
    simp only [Mono.suffix, Finset.sum_filter]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp [shift, Fin.is_le]
    apply sum_congr rfl
    intro j _
    rfl
  unfold prefixDegree
  omega

theorem shift_injective_at_degree {v w : Mono (m+1)}
    (hd : v.deg = w.deg) (he : shift v = shift w) : v = w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hv := shift_degree v
    have hw := shift_degree w
    rw [he] at hv
    omega
  · simpa [shift] using congrFun he j.succ

/-- D can be the last nonempty degree in each prefix, or any smaller choice. -/
def Witnessed (J : Set (Mono m)) (D : ℕ → ℕ) : Prop :=
  ∀ i : Fin m, ∃ r : Mono m, r ∉ J ∧ inLevel i.val r ∧ D i.val ≤ r.deg

theorem shift_standard {J : Set (Mono (m+1))} {D : ℕ → ℕ}
    (hJ : SquareStaircase J) (hw : Witnessed J D)
    {v : Mono (m+1)} (he : Envelope D 0 v) : shift v ∉ J := by
  intro h
  obtain ⟨g, hg, hle⟩ := exists_minimal_divisor h
  have hg0 : g ≠ 0 := by
    intro eq
    obtain ⟨r, hr, _, _⟩ := hw 0
    exact hr (hJ.1 g hg.1 r (by rw [eq]; exact fun _ => Nat.zero_le _))
  have hp : (univ.filter (fun i => 0 < g i)).Nonempty := by
    by_contra hn
    apply hg0
    funext i
    by_contra! ne
    exact hn ⟨i, mem_filter.mpr ⟨mem_univ i, Nat.pos_of_ne_zero ne⟩⟩
  let k := (univ.filter (fun i => 0 < g i)).max' hp
  have hpk : 0 < g k := (mem_filter.mp (Finset.max'_mem _ hp)).2
  have lev : inLevel (k.val+1) g := by
    intro j hj
    by_contra! hj'
    have hmem : j ∈ univ.filter (fun i => 0 < g i) :=
      mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hj'⟩
    have hk : j ≤ k := Finset.le_max' _ _ hmem
    omega
  have hs0 : g.suffix (k.val+1) = 0 := by
    exact sum_eq_zero (fun j hj => lev j (mem_filter.mp hj).2)
  have hprefix : g.deg ≤ prefixDegree (shift v) (k.val+1) := by
    let q : Mono (m+1) := shift v - g
    have heq : shift v = g + q := by
      funext j
      exact (Nat.add_sub_of_le (hle j)).symm
    have hd : (g + q).deg = g.deg + q.deg := by
      simp [Mono.deg, Finset.sum_add_distrib]
    have hs := suffix_add g q (k.val+1)
    have hqd := q.suffix_le_deg (k.val+1)
    change (g + q).suffix _ = _ at hs
    unfold prefixDegree
    rw [heq, hd, hs, hs0]
    omega
  rw [shift_prefix] at hprefix
  obtain ⟨r, hr, hl, hD⟩ := hw k
  have hk := smaller_degree_of_prefix_standard hJ.1 hJ.2.1 hg
    (show ¬ inLevel k.val g from fun hl' => (Nat.ne_of_gt hpk) (hl' k le_rfl)) hr hl
  have := he k.val k.isLt
  omega

end F4Support.SquareMQ
