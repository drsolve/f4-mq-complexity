import F4Proofs.Staircase.Reachability
import F4Proofs.Ranks.PathRank

namespace F4Support.SquareMQ

open Finset Mono
open scoped Classical

variable {m : ℕ}

/-- Degree in the first j variables (the paper indexes variables from one). -/
def prefixDegree (v : Mono m) (j : ℕ) := v.deg - v.suffix j

theorem prefix_mono (v : Mono m) : Monotone (prefixDegree v) := by
  intro i j hij
  exact Nat.sub_le_sub_left (v.suffix_anti hij) _

def Envelope (D : ℕ → ℕ) (C : ℕ) (v : Mono m) : Prop :=
  ∀ j, j < m → prefixDegree v j ≤ D j + C

noncomputable def envelopeSlice (m d : ℕ) (D : ℕ → ℕ) (C : ℕ) : Finset (Mono m) :=
  (degSlice m d).filter (Envelope D C)

/-- Removing the C smallest variable indices removes as much as possible from
    every prefix simultaneously. -/
theorem prefix_trunc (v : Mono m) (C j : ℕ) :
    prefixDegree (v.trunc (v.deg - C)) j = prefixDegree v j - C := by
  simp only [prefixDegree, deg_trunc, suffix_trunc]
  omega

theorem envelope_strip {D : ℕ → ℕ} {C : ℕ} {v : Mono m} (h : Envelope D C v) :
    Envelope D 0 (v.trunc (v.deg - C)) := by
  intro j hj
  rw [prefix_trunc]
  have := h j hj
  omega

theorem card_envelope_slack (D : ℕ → ℕ) {d C : ℕ} (hCd : C ≤ d) :
    (envelopeSlice m d D C).card ≤
      (m + C - 1).choose C * (envelopeSlice m (d - C) D 0).card := by
  classical
  let strip (v : Mono m) := v.trunc (d - C)
  let split (v : Mono m) : Mono m × Mono m := (v - strip v, strip v)
  have reassemble (v : Mono m) : (split v).1 + (split v).2 = v := by
    funext i
    exact Nat.sub_add_cancel (trunc_le (d - C) v i)
  have hb : (envelopeSlice m d D C).image split ⊆
      (degSlice m C) ×ˢ (envelopeSlice m (d - C) D 0) := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    obtain ⟨hd, hen⟩ := mem_filter.mp hv
    have hdeg := mem_degSlice.mp hd
    have hs : (strip v).deg = d - C := by simp [strip, deg_trunc, hdeg]
    have hsum := congrArg Mono.deg (reassemble v)
    have hsum' : (v - strip v).deg + (strip v).deg = v.deg := by
      simpa [Mono.deg, split, Finset.sum_add_distrib] using hsum
    refine mem_product.mpr ⟨mem_degSlice.mpr (by change (v - strip v).deg = C; omega),
      mem_filter.mpr ⟨mem_degSlice.mpr hs, ?_⟩⟩
    simpa [split, strip, hdeg] using envelope_strip hen
  have hinj : Function.Injective split := by
    intro a b hab
    rw [← reassemble a, ← reassemble b, hab]
  calc
    _ = ((envelopeSlice m d D C).image split).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hb
    _ = _ := by rw [Finset.card_product, card_degSlice]

/-- The prefix Hilbert identities of §2 used by the lattice count of §3. -/
structure CountingProfile (m : ℕ) (D : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop where
  base : 0 < H 1 0
  split : ∀ j, 0 < j → j < m → ∀ s, s ≤ D j →
    before (H j) (s+1) = H (j+1) s
  top : H m = m.choose
  last : D (m-1) < m

private theorem rank_fits {D H} (profile : CountingProfile m D H)
    {v : Mono m} (hv : Envelope D 0 v) {j : ℕ} (hj : j < m) :
    pathRank H (prefixDegree v) j < H (j+1) (prefixDegree v j) := by
  apply pathRank_lt
  · simpa [prefixDegree] using profile.base
  · exact fun i _ => prefix_mono v (Nat.le_succ i)
  · intro i hi
    have his : i+1 < m := by omega
    exact (profile.split (i+1) (by omega) his _ (by simpa using hv (i+1) his)).le

private theorem before_eq_sum (f : ℕ → ℕ) (s : ℕ) :
    before f s = ∑ i ∈ range s, f i := by
  induction s with
  | zero => simp [before]
  | succ s ih => rw [before, ih, sum_range_succ]

theorem card_envelope_zero {D H} (profile : CountingProfile (m+1) D H) (d : ℕ) :
    (envelopeSlice (m+1) d D 0).card < 2 ^ (m+1) := by
  classical
  let code := fun v : Mono (m+1) => pathRank H (prefixDegree v) (m+1)
  let E := envelopeSlice (m+1) d D 0
  have bound {v : Mono (m+1)} (hv : v ∈ E) :
      code v < before ((m+1).choose) (m+1) := by
    have hen := (mem_filter.mp hv).2
    have hr := rank_fits profile hen (Nat.lt_succ_self m)
    have hcap := hen m (Nat.lt_succ_self m)
    have hc : D m < m+1 := by simpa using profile.last
    have hs : prefixDegree v m + 1 ≤ m+1 := by omega
    have hle := before_mono hs (H (m+1))
    change before (H (m+1)) (prefixDegree v m) + H (m+1) (prefixDegree v m) ≤ _ at hle
    change before (H (m+1)) (prefixDegree v m) + pathRank H (prefixDegree v) m < _
    rw [← profile.top]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) hle
  have inj : Set.InjOn code E := by
    intro v hv w hw eq
    obtain ⟨vd, ve⟩ := mem_filter.mp hv
    obtain ⟨wd, we⟩ := mem_filter.mp hw
    have ed : v.deg = w.deg := (mem_degSlice.mp vd).trans (mem_degSlice.mp wd).symm
    have ep := pathRank_injective_prefix (fun i hi => rank_fits profile ve hi)
      (fun i hi => rank_fits profile we hi) eq
    apply eq_of_suffix_eq
    intro i
    by_cases hi : i < m+1
    · have h := ep i hi
      change v.deg - v.suffix i = w.deg - w.suffix i at h
      have := v.suffix_le_deg i
      have := w.suffix_le_deg i
      omega
    · rw [v.suffix_of_le (by omega), w.suffix_of_le (by omega)]
  have hcard : E.card ≤ before ((m+1).choose) (m+1) := by
    calc
      E.card = (E.image code).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ (range (before ((m+1).choose) (m+1))).card := by
        apply card_le_card
        intro a ha
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (bound hv)
      _ = _ := card_range _
  have htotal := Nat.sum_range_choose (m+1)
  rw [sum_range_succ, Nat.choose_self, ← before_eq_sum] at htotal
  change E.card < _
  omega

theorem card_envelope_two {D H} (profile : CountingProfile (m+1) D H) {d : ℕ}
    (hd : 2 ≤ d) :
    (envelopeSlice (m+1) d D 2).card <
      (m+2).choose 2 * 2 ^ (m+1) := by
  have h := card_envelope_slack (m := m+1) D hd
  have hpos : 0 < (m+2).choose 2 := Nat.choose_pos (by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left (card_envelope_zero profile (d-2)) hpos
  have he : m+1+2-1 = m+2 := by omega
  rw [he] at h
  exact lt_of_le_of_lt h hlt

end F4Support.SquareMQ
