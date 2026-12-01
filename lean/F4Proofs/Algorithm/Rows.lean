import F4Proofs.Algorithm.PairOrder

namespace F4Support
namespace Pairs

open Finset
open Mono
open scoped Classical

variable {n : ℕ}

theorem lt_pred_of_lt_of_lt {a b m : ℕ} (hab : a < b) (hb : b < m) :
    a < m - 1 := by
  cases m with
  | zero => exact absurd hb (Nat.not_lt_zero _)
  | succ c =>
      have hbc : b ≤ c := Nat.le_of_lt_succ hb
      simpa using Nat.lt_of_lt_of_le hab hbc

theorem card_filter_lt_pred :
    ((univ : Finset (Fin n)).filter fun k : Fin n => (k : ℕ) < n - 1).card
      ≤ n - 1 := by
  classical
  have hmaps : ∀ k ∈ (univ : Finset (Fin n)).filter fun k : Fin n => (k : ℕ) < n - 1,
      (k : ℕ) ∈ Finset.range (n - 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr hk
  have hinj : Set.InjOn (fun k : Fin n => (k : ℕ))
      ↑((univ : Finset (Fin n)).filter fun k : Fin n => (k : ℕ) < n - 1) := by
    intro a _ b _ hab
    exact Fin.val_injective hab
  have h := Finset.card_le_card_of_injOn (fun k : Fin n => (k : ℕ)) hmaps hinj
  rwa [Finset.card_range] at h

/-- Largest occupied zero-based index, hence `maxv(v) - 1` in the paper.
The value on the constant monomial is zero. -/
noncomputable def maxVarIndex (v : Mono n) : ℕ :=
  univ.sup (fun i : Fin n => if 0 < v i then i.val else 0)

theorem index_le_maxVarIndex {v : Mono n} {t : Fin n} (ht : 0 < v t) :
    t.val ≤ maxVarIndex v := by
  simpa [maxVarIndex, ht] using
    (Finset.le_sup (s := univ) (f := fun i : Fin n => if 0 < v i then i.val else 0)
      (mem_univ t))

theorem maxVarIndex_le (v : Mono n) : maxVarIndex v ≤ n - 1 := by
  apply Finset.sup_le
  intro i _
  have := i.isLt
  split_ifs <;> omega

/-- The sharper pair bound in the paper, before replacing each generator's
largest variable index by the ambient number of variables. -/
theorem card_sel_le_generator_sum (G : GMUpdate n) (hn : 0 < n) {d : ℕ}
    (Sel : Finset (Mono n × Mono n))
    (hSel : ∀ p ∈ Sel, (p.1, p.2) ∈ G.Sel d)
    (hdegree : ∀ p ∈ Sel, p.1.deg ≤ p.2.deg)
    (horder : ∀ p ∈ Sel, p.1.deg = p.2.deg → dle p.2 p.1)
    (Gd1 : Finset (Mono n))
    (hGd1 : ∀ p ∈ Sel, p.2.deg + 1 = d → p.2 ∈ Gd1)
    (hinj : ∀ p ∈ Sel, ∀ q ∈ Sel, p.2 = q.2 →
      mlcm p.1 p.2 = mlcm q.1 q.2 → p = q) :
    Sel.card ≤ ∑ v ∈ Gd1, maxVarIndex v := by
  classical
  have key : ∀ p : Mono n × Mono n, ∃ k : Fin n, p ∈ Sel →
      p.2 ∈ Gd1 ∧ k.val < maxVarIndex p.2 ∧
        mlcm p.1 p.2 = fun i => p.2 i + if i = k then 1 else 0 := by
    intro p
    by_cases hp : p ∈ Sel
    · obtain ⟨hgd, k, hL, t, hkt, ht⟩ :=
        type_one_later G (hSel p hp) (hdegree p hp) (horder p hp)
      exact ⟨k, fun _ => ⟨hGd1 p hp hgd,
        lt_of_lt_of_le hkt (index_le_maxVarIndex ht), hL⟩⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h hp⟩
  choose k hk using key
  let f : (Mono n × Mono n) → Sigma (fun _ : Mono n => ℕ) :=
    fun p => ⟨p.2, (k p).val⟩
  have hmaps : ∀ p ∈ Sel, f p ∈ Gd1.sigma (fun v => range (maxVarIndex v)) := by
    intro p hp
    exact Finset.mem_sigma.mpr ⟨(hk p hp).1, mem_range.mpr (hk p hp).2.1⟩
  have hinjOn : Set.InjOn f ↑Sel := by
    intro p hp q hq heq
    have hv : p.2 = q.2 := congrArg Sigma.fst heq
    have hidx : k p = k q := Fin.ext (congrArg (fun x => x.2) heq)
    apply hinj p hp q hq hv
    rw [(hk p hp).2.2, (hk q hq).2.2, hv, hidx]
  have h := Finset.card_le_card_of_injOn f hmaps hinjOn
  simpa only [Finset.card_sigma, Finset.card_range] using h

/-- Equal-lcm deduplication is local to a later endpoint's insertion. -/
theorem card_sel_le_rows (G : GMUpdate n) (hn : 0 < n) {d : ℕ}
    (Sel : Finset (Mono n × Mono n))
    (hSel : ∀ p ∈ Sel, (p.1, p.2) ∈ G.Sel d)
    (hdegree : ∀ p ∈ Sel, p.1.deg ≤ p.2.deg)
    (horder : ∀ p ∈ Sel, p.1.deg = p.2.deg → dle p.2 p.1)
    (Gd1 : Finset (Mono n))
    (hGd1 : ∀ p ∈ Sel, p.2.deg + 1 = d → p.2 ∈ Gd1)
    (hinj : ∀ p ∈ Sel, ∀ q ∈ Sel, p.2 = q.2 →
      mlcm p.1 p.2 = mlcm q.1 q.2 → p = q) :
    Sel.card ≤ (n - 1) * Gd1.card := by
  calc
    Sel.card ≤ ∑ v ∈ Gd1, maxVarIndex v :=
      card_sel_le_generator_sum G hn Sel hSel hdegree horder Gd1 hGd1 hinj
    _ ≤ ∑ _v ∈ Gd1, (n - 1) :=
      Finset.sum_le_sum (fun v _ => maxVarIndex_le v)
    _ = (n - 1) * Gd1.card := by simp [Nat.mul_comm]

end Pairs
end F4Support
