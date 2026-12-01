import F4Proofs.Finite.Checks.M4bCell
import F4Proofs.Hilbert.HighOrderSpan
import F4Proofs.Hilbert.OrderCutoff
import F4Proofs.Ranks.IncreasingKeep

namespace F4Support.SquareMQ

def fourthDegree (r e W : ℚ) := (1-r)/(1+W)+2*e

/-- The first test runs in the order coordinate, the others in degree.
The fourth ratio can also use a forward barrier on the fourth row. -/
def DecCell.rowCheck (c : DecCell) (o g : ℕ) (w : ℚ) : Bool :=
  let e := c.eps
  let cap := c.D+e
  let T := fourthDegree c.lo e c.W
  decide ((o:ℚ) ≤ 5000*c.lo ∧ 0 ≤ c.lo ∧ e=1/5000 ∧ 0 ≤ c.factor ∧ 1 ≤ c.W) &&
  orderCutoffTest (1+c.hi-2*c.D) c.lo e (1+c.hi-2*c.D) o &&
  spanAfterTest c.lo c.D g &&
  upperPathCheck (c.hi-e) e cap c.U (if c.s=2 then 3 else g+2) &&
  upperPathCheck c.hi e cap c.factor 1 &&
  lowerPathCheck c.lo c.D g && decide (1 ≤ c.factor*lowProduct c.lo c.D c.s g) &&
  (upperPathCheck c.hi e cap c.W (2*g+1) ||
   decide (1<w ∧ w ≤ 2 ∧ T*(w^2-1) ≤ (1-(c.hi+2*e))*w-(1+c.hi+4*e)))

theorem DecCell.row_bounds (c : DecCell) {o g : ℕ} {w : ℚ} (ok : c.rowCheck o g w=true)
    {m k v : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) (i : Fin m)
    (hk : 0<k) (order : i.val+1+k=m) (hm : 5000 ≤ m) (mid : 250*k ≤ 3*m)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    (lo : (m:ℝ)*c.lo ≤ k) (hi : (k:ℝ) ≤ m*((c.hi:ℝ)-c.eps))
    (dec : cutoff J (i.val-1) ≤ v+1) (drop : v+2 ≤ cutoff J i.val)
    (group : c.s=min 3 (cutoff J i.val-v)) :
    ((cutoff J (i.val-1):ℝ) ≤ m*c.D) ∧
      cutoff J (i.val-1)+1 ≤ cutoff J i.val ∧
      prefixRatio J (i.val+1) (v-1) ≤ c.U ∧
      prefixHeight J i.val (cutoff J (i.val-1)) ≤ c.factor*prefixHeight J i.val v ∧
      prefixRatio J i.val (cutoff J (i.val-3)-1) ≤ c.W := by
  simp only [DecCell.rowCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fits,pr,eps,fpos,wp⟩,sturm⟩,gap⟩,localTest⟩,peakTest⟩,lowTest⟩,prod⟩,fourth⟩ := ok
  let D := cutoff J i.val
  let N := cutoff J (i.val-1)
  let D4 := cutoff J (i.val-3)
  let K := k+1
  let j := i.val-1
  let l := i.val-3
  have hiRow : i.val+1<m := by omega
  obtain ⟨deep,d4pos⟩ := t10_prefix_indices hJ hiRow span
  have ji : j+1=i.val := by dsimp [j]; omega
  have ord : j+1+K=m := by dsimp [K]; omega
  have mR : (5000:ℝ) ≤ m := by exact_mod_cast hm
  have pm : (0:ℝ)<m := by linarith
  have epos : 1 ≤ (m:ℝ)*c.eps := by rw [eps]; push_cast; linarith
  have efrac : 1/(m:ℝ) ≤ c.eps := (div_le_iff₀ pm).mpr (by linarith only [epos])
  have kr : (K:ℝ)=(k:ℝ)+1 := by simp [K]
  have Kh : (K:ℝ) ≤ m*c.hi := by linarith only [kr,hi,epos]
  have Kl : (m:ℝ)*c.lo ≤ K := by linarith
  have size : o ≤ k := by
    have f : (o:ℝ) ≤ 5000*c.lo := by exact_mod_cast fits
    exact_mod_cast (f.trans ((mul_le_mul_of_nonneg_right mR (by exact_mod_cast pr)).trans lo))
  have Dtop := cutoff_le_of_order_test hJ i (k := k) (by omega) size lo Kh epos sturm
  change (D:ℝ) ≤ m*c.D at Dtop
  have nested {a b : ℕ} (ab : a ≤ b) (bm : b<m) : cutoff J a ≤ cutoff J b := by
    apply (prefix_nonempty_iff_le_cutoff hJ ⟨b,bm⟩ _).1
    exact prefix_nonempty_up_level ab ((prefix_nonempty_iff_le_cutoff hJ ⟨a,by omega⟩ _).2 le_rfl)
  have bounds {t Q : ℕ} (start : l ≤ t) (endp : t+1 ≤ i.val) (ord' : t+1+Q=m) :
      cutoff J t+1 ≤ cutoff J (t+1) ∧ cutoff J (t+1) ≤ cutoff J t+g := by
    have qk : k ≤ Q ∧ Q ≤ k+3 := by dsimp [l] at start; omega
    have dloc := cutoff_growth_bound hJ (⟨t,by omega⟩ : Fin m) (K := Q+1) (by change t+(Q+1)=m; omega)
    change 2*m < 5*cutoff J t+10*(Q+1)+13 at dloc
    have first := cutoff_gap_of_twice_order hJ (by omega : t+1<m) ord' (by omega)
    refine ⟨first,gap_of_spanAfterTest hJ (by omega) ord' (lo.trans (by exact_mod_cast qk.1)) ?_ ?_ gap⟩
    · have n : m ≤ 10*cutoff J t := by omega
      have rr := (Nat.cast_le (α := ℝ)).mpr n
      push_cast at rr; linarith
    · exact (Nat.cast_le.mpr (nested endp i.isLt)).trans Dtop
  have lj : l+2=j := by dsimp [l,j]; omega
  have room := bounds (t := j) (by omega) (by omega) ord
  have gapN : D ≤ N+g := by simpa only [ji] using room.2
  have roomN : N+1 ≤ D := by simpa [N,D,ji] using room.1
  have gap4 : N ≤ D4+2*g := by
    have ol : l+1+(k+3)=m := by dsimp [l]; omega
    have oa : l+1+1+(k+2)=m := by dsimp [l]; omega
    have a := (bounds le_rfl (by omega) ol).2
    have b := (bounds (by omega : l ≤ l+1) (by omega) oa).2
    change cutoff J j ≤ cutoff J l+2*g
    rw [show l+1+1=j by omega] at b
    omega
  have nD : (N:ℝ) ≤ D := by exact_mod_cast (by omega : N ≤ D)
  have nh : (N:ℝ) ≤ m*c.D := nD.trans Dtop
  have degD : ((D:ℝ)+1)/m ≤ (c.D+c.eps:ℚ) := by
    apply (div_le_iff₀ pm).mpr; push_cast; linarith only [Dtop,epos]
  have degN : ((N:ℝ)+1)/m ≤ (c.D+c.eps:ℚ) := by
    apply (div_le_iff₀ pm).mpr; push_cast; linarith only [nh,epos]
  have khi : (K:ℝ)/m ≤ c.hi := (div_le_iff₀ pm).mpr (by linarith)
  have seedD := prefixRatio_at_peak_le_one hJ hiRow (by omega)
  have seedN := prefixRatio_at_peak_le_one hJ (by omega : j+1<m) (by omega : cutoff J j ≤ cutoff J (j+1))
  have runN {t n : ℕ} {U : ℚ} (check : upperPathCheck c.hi c.eps (c.D+c.eps) U n=true)
      (left : t ≤ N) (dist : N ≤ t+n) : prefixRatio J i.val t ≤ U := by
    rw [←ji]
    exact backward_upper_path hJ (by omega) ord room.1 seedN left dist khi efrac degN check
  have grp : c.s ≤ D-v := group ▸ min_le_right _ _
  refine ⟨nh,roomN,?_,?_,?_⟩
  · apply backward_upper_path hJ hiRow order (by change D+1 ≤ _; omega) seedD (by change v-1 ≤ D; omega)
      (n := if c.s=2 then 3 else g+2) (by change D ≤ v-1+_; split <;> omega)
      (by apply (div_le_iff₀ pm).mpr; push_cast; linarith only [hi]) efrac degD localTest
  · by_cases early : v<N
    · have next : v+1=N := by change N ≤ v+1 at dec; omega
      have near := runN peakTest early.le (by omega)
      exact (div_le_iff₀ (prefixHeight_pos hJ i.isLt (by change v ≤ D; omega))).mp
        (by simpa only [prefixRatio,next] using near)
    · have ans := peak_le_of_lower_path hJ (by omega : j+1<m) ord (D := D) (by rw [ji])
          (by omega : N ≤ v) (by omega : v+c.s ≤ D) gapN
          ((le_div_iff₀ pm).mpr (by linarith only [Kl])) ((div_le_iff₀ pm).mpr (by linarith only [Dtop])) lowTest fpos prod
      rwa [ji] at ans
  · have dN : D4 ≤ N := nested (by omega : i.val-3 ≤ i.val-1) (by omega)
    rcases fourth with path | ⟨pw,top,bar⟩
    · exact runN path (by change D4-1 ≤ N; omega) (by change N ≤ D4-1+(2*g+1); change 1 ≤ D4 at d4pos; omega)
    · let T := fourthDegree c.lo c.eps c.W
      have castBar : (T:ℝ)*((w:ℝ)^2-1) ≤ (1-((c.hi:ℝ)+2*c.eps))*w-(1+c.hi+4*c.eps) := by exact_mod_cast bar
      have qw : (1:ℝ)<w := by exact_mod_cast pw
      have qw2 : (w:ℝ)≤2 := by exact_mod_cast top
      have kg : ((k+3:ℕ):ℝ)=(k:ℝ)+3 := by push_cast; rfl
      have upper : (k:ℝ)+3 ≤ m*((c.hi:ℝ)+2*c.eps) := by linarith only [hi,epos]
      have upper' := mul_le_mul_of_nonneg_right upper (by linarith : (0:ℝ) ≤ w)
      have midR : 250*(k:ℝ) ≤ 3*m := by exact_mod_cast mid
      have ol : l+1+(k+3)=m := by dsimp [l]; omega
      have loc := cutoff_after_barrier hJ (by omega : l+1<m) ol (bounds le_rfl (by omega) ol).1
          (T := (m:ℝ)*T) qw (by linarith) (by rw [kg]; linarith only [mul_le_mul_of_nonneg_left castBar pm.le,upper',upper,epos])
      change (m:ℝ)*T < (D4:ℝ)+1 at loc
      have raw := prefixRatio_forward_ceiling hJ (by omega : j+1<m) ord room.1 (by change D4-1 ≤ N; omega)
      rw [ji] at raw
      apply raw.trans; apply (div_le_iff₀ (by positivity)).mpr
      change 1 ≤ D4 at d4pos
      rw [Nat.cast_sub d4pos,Nat.cast_one]
      have wpos : (0:ℝ)<1+c.W := by
        have hwp : (1:ℝ) ≤ c.W := by exact_mod_cast wp
        linarith only [hwp]
      have id : (T:ℝ)*(1+c.W)=1-c.lo+2*c.eps*(1+c.W) := by
        dsimp [T,fourthDegree]; push_cast; field_simp <;> ring
      have scaled := mul_lt_mul_of_pos_right loc wpos
      have adj := mul_le_mul_of_nonneg_right epos wpos.le
      change (m:ℝ)-K-((D4:ℝ)-1) ≤ c.W*((D4:ℝ)-1+1)
      linarith only [scaled,congrArg (fun z : ℝ => (m:ℝ)*z) id,adj,Kl,
        (by exact_mod_cast wp : (1:ℝ) ≤ c.W)]


/-- Closed rectangles carrying both rank and actual-row certificates. -/
def DecCell.RowCover (a b l u : ℚ) (s : ℕ) : Prop :=
  ∀ ρ θ : ℝ, (a:ℝ) ≤ ρ → ρ ≤ b → (l:ℝ) ≤ θ → θ ≤ u →
  ∃ (c : DecCell) (o g : ℕ) (w : ℚ), c.check=true ∧ c.rowCheck o g w=true ∧ c.s=s ∧
    (c.lo:ℝ) ≤ ρ ∧ ρ ≤ (c.hi:ℝ)-c.eps ∧ (c.num:ℝ)/c.den ≤ θ ∧ θ ≤ c.t

theorem DecCell.RowCover.cell (c : DecCell) {o g w} (rank : c.check=true) (rows : c.rowCheck o g w=true)
    {a b l u : ℚ} {s : ℕ}
    (ends : c.lo=a ∧ c.hi-c.eps=b ∧ (c.num:ℚ)/c.den=l ∧ c.t=u ∧ c.s=s) :
    DecCell.RowCover a b l u s := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ends
  intro ρ θ ll hh bot top
  push_cast at bot hh
  exact ⟨c,o,g,w,rank,rows,rfl,ll,hh,bot,top⟩

theorem DecCell.RowCover.parameter {a b d l u s} (left : DecCell.RowCover a b l u s)
    (right : DecCell.RowCover b d l u s) : DecCell.RowCover a d l u s := by
  intro ρ θ lo hi bot top
  rcases le_total ρ (b:ℝ) with cmp | cmp
  · exact left ρ θ lo cmp bot top
  · exact right ρ θ cmp hi bot top

theorem DecCell.RowCover.rounding {a b l t u s} (low : DecCell.RowCover a b l t s)
    (high : DecCell.RowCover a b t u s) : DecCell.RowCover a b l u s := by
  intro ρ θ lo hi bot top
  rcases le_total θ (t:ℝ) with cmp | cmp
  · exact low ρ θ lo hi bot cmp
  · exact high ρ θ lo hi cmp top

end F4Support.SquareMQ
