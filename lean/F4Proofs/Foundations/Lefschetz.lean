import F4Proofs.Foundations.Counts

namespace F4Support
open Finset Mono
open scoped Classical

/-- Multiplication by a fixed monomial preserves the grevlex order. -/
theorem shifted_max {n : ℕ} (S : Finset (Mono n)) (τ z : Mono n)
    (hmax : ∀ u ∈ S, dle u τ) :
    ∀ v ∈ S.image (fun u => u + z), dle v (τ + z) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact dle_add_iff.mpr (hmax u hu)

/-- Shift preservation and symmetric Hilbert dimensions give reflection of
standard sets. Shift preservation is the algebraic input from a Lefschetz map. -/
theorem standard_reflection {n : ℕ} (S T : Finset (Mono n)) (z : Mono n)
    (hshift : ∀ u ∈ S, u + z ∈ T) (hdim : S.card = T.card) :
    T = S.image (fun u => u + z) := by
  classical
  have hinj : Function.Injective (fun u : Mono n => u + z) := by
    intro u v huv
    funext i
    have h := congrFun huv i
    exact Nat.add_right_cancel h
  have hsub : S.image (fun u => u + z) ⊆ T := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact hshift u hu
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj, hdim])).symm

/-- Dividing a common variable power injects a set of degree-d columns into
all monomials of the remaining degree. -/
theorem card_columns_of_common_power {n d a : ℕ} (C : Finset (Mono n)) (j : Fin n)
    (hdeg : ∀ u ∈ C, u.deg = d) (hpow : ∀ u ∈ C, a ≤ u j) :
    C.card ≤ (n + (d-a) - 1).choose (d-a) := by
  classical
  let f : Mono n → Mono n := fun u i => if i = j then u i - a else u i
  have hmaps : ∀ u ∈ C, f u ∈ degSlice n (d-a) := by
    intro u hu
    rw [mem_degSlice]
    exact (deg_sub_single u j a (hpow u hu)).trans (by rw [hdeg u hu])
  have hinj : Set.InjOn f ↑C := by
    intro u hu v hv huv
    funext i
    have heq := congrFun huv i
    change (if i = j then u i - a else u i) =
      (if i = j then v i - a else v i) at heq
    by_cases hij : i = j
    · subst i
      simp only [ite_true] at heq
      have h1 := hpow u hu
      have h2 := hpow v hv
      omega
    · simpa only [if_neg hij] using heq
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq (card_degSlice n (d-a))

/-- Below a grevlex threshold, the last-variable exponent cannot decrease. -/
theorem last_power_of_dle {n : ℕ} {u v : Mono (n+1)}
    (hdeg : u.deg = v.deg) (hle : dle u v) : v (Fin.last n) ≤ u (Fin.last n) := by
  rcases hle with h | rfl
  · obtain ⟨i, hi, htail⟩ := (dlt_iff_exists_exp hdeg).mp h
    by_cases hilast : i = Fin.last n
    · subst i; omega
    · have hlt : (i : ℕ) < (Fin.last n : ℕ) := by
        have hb := i.isLt
        have hne : i.val ≠ n := by simpa [Fin.ext_iff] using hilast
        simp only [Fin.val_last]; omega
      exact (htail (Fin.last n) hlt).symm.le
  · exact le_refl _

/-- A reflected extremal monomial forces the declining column envelope. -/
theorem card_columns_below_shift {n d a : ℕ} (C : Finset (Mono (n+1)))
    (τ : Mono (n+1)) (hdeg : τ.deg = d)
    (hC : ∀ u ∈ C, u.deg = d ∧ dle u τ)
    (hpow : a ≤ τ (Fin.last n)) :
    C.card ≤ (n+1 + (d-a) - 1).choose (d-a) := by
  apply card_columns_of_common_power C (Fin.last n) (fun u hu => (hC u hu).1)
  intro u hu
  exact hpow.trans (last_power_of_dle ((hC u hu).1.trans hdeg.symm) (hC u hu).2)

/-- With t=d-2 and a=max(0,2t-m), the remaining degree is exactly the
Lefschetz envelope 2+min(t,m-t), throughout 2 ≤ d ≤ m+2. -/
theorem lefschetz_remaining_degree {m d : ℕ} (hd : 2 ≤ d) (hmax : d ≤ m+2) :
    d - (2*(d-2)-m) = 2 + min (d-2) (m+2-d) := by
  omega

/-- Tail-truncation support converts a last-variable power of the threshold
into a bound on the entire column region. -/
theorem anchored_card_of_power {n d a : ℕ} (hd : 2 ≤ d)
    (τ : Mono (n+1)) (hτ : τ.deg = d-2) (ha : a ≤ τ (Fin.last n)) :
    (anchored d τ).card ≤ (n+1 + (d-a)-1).choose (d-a) := by
  apply card_columns_of_common_power (anchored d τ) (Fin.last n)
  · intro u hu
    exact mem_degSlice.mp (Finset.mem_filter.mp hu).1
  · intro u hu
    obtain ⟨hud, hle⟩ := Finset.mem_filter.mp hu
    have hud' := mem_degSlice.mp hud
    have htdeg : (u.trunc (d-2)).deg = τ.deg := by
      rw [deg_trunc, hud', hτ]
      omega
    exact ha.trans ((last_power_of_dle htdeg hle).trans (trunc_le (d-2) u (Fin.last n)))

/-- The uniform envelope B_d, from the specialised-system degree cutoff E. -/
theorem uniform_column_bound {n d E : ℕ} (hd : 2 ≤ d)
    (τ : Mono (n+1)) (hτ : τ.deg = d-2)
    (hcut : d-2-E ≤ τ (Fin.last n)) :
    (anchored d τ).card ≤ (n+1 + min d (E+2)-1).choose (min d (E+2)) := by
  have h := anchored_card_of_power hd τ hτ hcut
  have heq : d - (d-2-E) = min d (E+2) := by omega
  simpa only [heq] using h

/-- The declining envelope L_d, from the reflected threshold's common power. -/
theorem lefschetz_column_bound {n d : ℕ} (hd : 2 ≤ d) (hmax : d ≤ (n+1)+2)
    (τ : Mono (n+1)) (hτ : τ.deg = d-2)
    (hreflect : 2*(d-2)-(n+1) ≤ τ (Fin.last n)) :
    (anchored d τ).card ≤
      (n+1 + (2 + min (d-2) (n+1+2-d))-1).choose (2 + min (d-2) (n+1+2-d)) := by
  have h := anchored_card_of_power hd τ hτ hreflect
  simpa only [lefschetz_remaining_degree hd hmax] using h

end F4Support
