import F4Proofs.Ranks.PeakWindow

namespace F4Support.SquareMQ

theorem actual_peak_window {m k s j : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) (hi : i.val+1<m) (order : i.val+1+k=m) (hm : 5000 ≤ m)
    (hs : s ≤ 3) (hj : j ≤ 6) (deep : 10 ≤ cutoff J i.val)
    (alive : cutoff J i.val+s+2 ≤ cutoff J (i.val+1)) :
    PeakWindow s j (fun v => prefixHeight J (i.val+1) (cutoff J i.val+v))
      (fun v => prefixHeight J (i.val+1) (cutoff J i.val-v))
      ((k:ℝ)/m) ((cutoff J i.val:ℝ)/m) (1/(m:ℝ)) := by
  let D := cutoff J i.val
  let H := prefixHeight J (i.val+1)
  have big : (5000:ℝ) ≤ m := by exact_mod_cast hm
  have pm : (0:ℝ)<m := by linarith
  have step (u : ℕ) (reach : u+2 ≤ cutoff J (i.val+1)) (left : u ≤ D+8) (right : D ≤ u+10) :
      ∃ t a : ℝ, |t-(D:ℝ)/m| ≤ 1/500 ∧ |a-(1+(k:ℝ)/m-(D:ℝ)/m)| ≤ 1/500 ∧
        t*(H (u+1)-H (u+2)) = a*(H u-H (u+1))+2*((k:ℝ)/m+1/m)*H (u+1) := by
    have h (v : ℕ) (hv : v ≤ cutoff J (i.val+1)) : (signedCoeff m k v:ℝ) = H v := by
      have val := signed_of_nonempty hJ order ((prefix_nonempty_iff_le_cutoff hJ (⟨i.val+1,hi⟩ : Fin m) v).2 hv)
      dsimp [H,prefixHeight]; exact_mod_cast val
    have eqn := (Int.cast_inj (α := ℝ)).mpr (signed_recurrence m k u)
    push_cast at eqn
    rw [h _ reach,h _ (by omega),h _ (by omega)] at eqn
    refine ⟨((u:ℝ)+2)/m,((m:ℝ)+k-u)/m,?_,?_,?_⟩
    · rw [←sub_div, abs_div,abs_of_pos pm,div_le_iff₀ pm,abs_le]
      have a : (u:ℝ) ≤ D+8 := by exact_mod_cast left
      have b : (D:ℝ) ≤ u+10 := by exact_mod_cast right
      constructor <;> linarith
    · have val : ((m:ℝ)+k-u)/m-(1+(k:ℝ)/m-(D:ℝ)/m)=((D:ℝ)-u)/m := by field_simp; ring
      rw [val,abs_div,abs_of_pos pm,div_le_iff₀ pm,abs_le]
      have a : (u:ℝ) ≤ D+8 := by exact_mod_cast left
      have b : (D:ℝ) ≤ u+10 := by exact_mod_cast right
      constructor <;> linarith
    · field_simp
      linarith only [eqn]
  change PeakWindow s j (fun v => H (D+v)) (fun v => H (D-v)) _ _ _
  have dep : 10 ≤ D := deep
  have endp : D+s+2 ≤ cutoff J (i.val+1) := alive
  constructor
  · simp
  · intro v; exact Nat.cast_nonneg _
  · intro v; exact Nat.cast_nonneg _
  · intro v _
    have none : prefixSlice J i.val (D+v+1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun hn => (by dsimp [D]; omega : ¬ D+v+1 ≤ cutoff J i.val) ((prefix_nonempty_iff_le_cutoff hJ i _).1 hn))
    have diff := hilbert_prefix_difference hJ i (D+v)
    rw [none,Finset.card_empty] at diff
    apply sub_nonneg.mpr
    dsimp [H,prefixHeight]; exact_mod_cast Nat.sub_eq_zero_iff_le.mp diff.symm
  · intro v _
    apply sub_nonneg.mpr
    exact prefixHeight_mono_before_peak hJ i.isLt (by omega) (by omega : D-v ≤ D)
  · exact ⟨by positivity,(div_le_div_iff₀ pm (by norm_num : (0:ℝ)<5000)).mpr (by linarith)⟩
  · intro v hv
    exact step (D+v) (by omega) (by omega) (by omega)
  · intro v hv
    let u := D-(v+2)
    have e1 : u+1=D-(v+1) := by dsimp [u]; omega
    have e2 : u+2=D-v := by dsimp [u]; omega
    obtain ⟨t,a,h1,h2,eq⟩ := step u (by omega) (by dsimp [u]; omega) (by omega)
    rw [e1,e2] at eq
    refine ⟨t,a,h1,h2,?_⟩
    change a*(H (D-(v+1))-H u)=_
    linarith only [eq]
  · let u := D-1
    have e1 : u+1=D := by dsimp [u]; omega
    have e2 : u+2=D+1 := by omega
    obtain ⟨t,a,h1,h2,eq⟩ := step u (by omega) (by omega) (by omega)
    rw [e1,e2] at eq
    refine ⟨t,a,h1,h2,?_⟩
    simp only [Nat.sub_zero,Nat.add_zero]
    change a*(H D-H u)=_
    linarith only [eq]

end F4Support.SquareMQ
