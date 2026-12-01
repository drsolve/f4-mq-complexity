import F4Proofs.Ranks.PeakWindowCases
import F4Proofs.Ranks.PeakWindowRow
import F4Proofs.Ranks.DecreasingKeep

namespace F4Support.SquareMQ

/-- The two-step trigger cannot occur at high order. The comparison at its
last degree is strict by the defining minimality of the mirror index. -/
theorem configTwo_excluded_high_order {m k y z a b : ℕ} {J : Set (Mono m)}
    (hJ : SquareStaircase J) (i : Fin m) (hk : 0<k) (order : i.val+1+k=m)
    (hm : 5000 ≤ m) (high : 3*m ≤ 250*k) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {κ : ℕ → ℝ} (S : MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) κ)
    (hy : cutoff J i.val < y) (zy : z=y+1) (az : a=z+1) (cap : a ≤ cutoff J (i.val+1))
    (one : thresholdAt J i z=thresholdAt J i y+2) (two : thresholdAt J i a=thresholdAt J i z+3)
    (hb : 0<b) (by' : b ≤ y-cutoff J i.val) (trig : mirrorTrigger (thresholdAt J i) κ y a b) : False := by
  let D := cutoff J i.val
  let E := cutoff J (i.val+1)
  let s := y-D
  let j := D-mirrorIndex J i y
  let T := thresholdAt J i
  let ρ := (k:ℝ)/m
  let τ := (D:ℝ)/m
  have hi : i.val+1<m := by omega
  have Dy : D<y := hy
  have e : a ≤ E := cap
  have sy : D+s=y := by dsimp [s]; omega
  have stepMax (d : ℕ) (hd : D ≤ d) (dy : d<y) : T (d+1) ≤ T d+3 := by
    have cv := S.chord (d+1) z 1 (by change D ≤ _; omega) (by omega) (by decide) (by omega) (by omega)
    rw [show d+1-1=d by omega,show z-1=y by omega] at cv
    change mirrorSample T κ (d+1)-mirrorSample T κ d < mirrorSample T κ z-mirrorSample T κ y at cv
    unfold mirrorSample at cv
    have k1 := S.rounded (d+1) (by change D < _; omega) (by omega)
    have k0 := S.pos d hd (by omega)
    have ky := S.rounded y hy (by omega)
    have kz := S.pos z (by omega) (by omega)
    have tz : (T z:ℝ)=T y+2 := by exact_mod_cast one
    by_contra! big
    have tt : (T d:ℝ)+4 ≤ T (d+1) := by exact_mod_cast (by omega : T d+4 ≤ T (d+1))
    linarith only [cv,k1,k0,ky,kz,tz,tt]
  have prefix_bound (u : ℕ) (hu : D+u ≤ y) : T (D+u) ≤ 3*u := by
    induction u with
    | zero => simpa [T,D] using (threshold_zero_before hJ i (a := D) le_rfl).le
    | succ u ih =>
      have bound := ih (by omega)
      have inc := stepMax (D+u) (by omega) (by omega)
      change T (D+u+1) ≤ 3*(u+1)
      omega
  have Tcap := prefix_bound s (by omega)
  rw [sy] at Tcap
  have idx (d : ℕ) : mirrorIndex J i d ≤ d := Nat.find_min' _ le_rfl
  have drop := configTwo_index_drop hJ i hi hy zy az cap one two hb by' trig
  change mirrorIndex J i y+2 ≤ D at drop
  have js : 2 ≤ j ∧ j ≤ 2*s := by
    change y-mirrorIndex J i y ≤ 3*s at Tcap
    dsimp [j]; omega
  obtain ⟨s5,s4,s3,s2⟩ := high_order_span_bounds hJ i hk order hm span
  change _ → E ≤ D+5 at s5
  change _ → E ≤ D+4 at s4
  change _ → E ≤ D+3 at s3
  change _ → E ≤ D+2 at s2
  have len := s5 high
  have ss : 1 ≤ s ∧ s ≤ 3 := by omega
  have seven := (mirror_span_regimes hJ i hi order span).1
  have loc := cutoff_growth_bound hJ i (K := k+1) (by omega)
  change 2*m < 5*D+10*(k+1)+13 at loc
  have tenth : m ≤ 10*D := by omega
  have depth : 10 ≤ D := by omega
  have H := actual_peak_window hJ i hi order hm ss.2 (by omega : j ≤ 6) depth (by change D+s+2 ≤ E; omega)
  have pm : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have rh {u v : ℕ} (hv : 0<v) (hyp : v*k ≤ u*m) : ρ ≤ (u:ℝ)/v := by
    apply (div_le_div_iff₀ pm (by exact_mod_cast hv)).mpr
    rw [mul_comm (k:ℝ)]
    exact_mod_cast hyp
  have rlo : (3:ℝ)/250 ≤ ρ := by
    apply (div_le_div_iff₀ (by norm_num) pm).mpr
    exact_mod_cast (by omega : 3*m ≤ k*250)
  have tlo : (1:ℝ)/10 ≤ τ := (div_le_div_iff₀ (by norm_num) pm).mpr (by
    rw [one_mul,mul_comm (D:ℝ)]; exact_mod_cast tenth)
  have tup : τ ≤ (83:ℝ)/200 := (div_le_iff₀ pm).mpr (by
    have top := high_order_degree_bound hJ i hk order hm span high
    change (D:ℝ)<_ at top
    linarith)
  apply H.exclude ss js rlo (rh (v := 200) (u := 9) (by decide) (by by_contra! h; have := s2 h.le; omega))
    (fun hs => rh (v := 125) (u := 3) (by decide) (by by_contra! h; have := s3 h.le; omega))
    (fun hs => rh (v := 200) (u := 3) (by decide) (by by_contra! h; have := s4 h.le; omega)) tlo tup
  · change prefixHeight J (i.val+1) (D+s) ≤ prefixHeight J (i.val+1) (D-j)
    rw [sy,show D-j=mirrorIndex J i y by dsimp [j]; omega]
    unfold prefixHeight
    exact_mod_cast height_at_mirror J i y
  · have ia : mirrorIndex J i a+3=mirrorIndex J i y := by
      unfold thresholdAt at one two
      have := idx y; have := idx z; have := idx a; omega
    have below : D-(j+4)<mirrorIndex J i a := by omega
    have strict := Nat.find_min (show ∃ p, (prefixSlice J (i.val+1) a).card ≤ (prefixSlice J (i.val+1) p).card from ⟨a,le_rfl⟩) below
    change prefixHeight J (i.val+1) (D-(j+4)) < prefixHeight J (i.val+1) (D+(s+2))
    rw [show D+(s+2)=a by omega]
    unfold prefixHeight
    exact_mod_cast lt_of_not_ge strict

end F4Support.SquareMQ
