import F4Proofs.Overdetermined.OverRestriction
import F4Proofs.Overdetermined.OverProfile

namespace F4Support.SquareMQ.Over

open Mono Finset
open scoped Classical

private abbrev appendLast {n : ℕ} (p : Mono n) (a : ℕ) : Mono (n+1) := Fin.snoc (α := fun _ => ℕ) p a
private abbrev low {n : ℕ} (v : Mono (n+1)) : Mono n := fun i => v i.castSucc
private theorem low_deg {n : ℕ} (v : Mono (n+1)) :
    (low v).deg + v (Fin.last n) = v.deg := (Fin.sum_univ_castSucc v).symm
private theorem low_snoc {n : ℕ} (p : Mono n) (a : ℕ) :
    low (appendLast p a) = p := by funext i; simp [low,appendLast]
private theorem snoc_deg {n : ℕ} (p : Mono n) (a : ℕ) :
    (appendLast p a : Mono (n+1)).deg = p.deg+a := by
  rw [← low_deg,low_snoc]; simp [appendLast]

private noncomputable def position {n : ℕ} (J : Set (Mono n)) (v : Mono n) :=
  ((standardSlice J v.deg).filter (fun w => dlt w v)).card

private theorem position_lt {n : ℕ} {J : Set (Mono n)} {v : Mono n} (hv : v ∉ J) :
    position J v < (standardSlice J v.deg).card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).2
    ⟨v,standard_mem.mpr ⟨rfl,hv⟩,fun h => dlt_irrefl v (mem_filter.mp h).2⟩

private theorem position_strict {n : ℕ} {J : Set (Mono n)} {v w : Mono n} (hv : v ∉ J)
    (deg : v.deg = w.deg) (lt : dlt v w) : position J v < position J w := by
  unfold position
  rw [deg]
  apply card_lt_card
  apply (ssubset_iff_of_subset (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,dlt_trans (mem_filter.mp hx).2 lt⟩)).2
  exact ⟨v,mem_filter.mpr ⟨standard_mem.mpr ⟨deg,hv⟩,lt⟩, fun h => dlt_irrefl _ (mem_filter.mp h).2⟩

private theorem position_inj {n : ℕ} {J : Set (Mono n)} {v w : Mono n}
    (hv : v ∉ J) (hw : w ∉ J) (deg : v.deg = w.deg) (eq : position J v = position J w) :
    v=w := by
  rcases dlt_trichotomy deg with h | h | h
  · exact ((position_strict hv deg h).ne eq).elim
  · exact h
  · exact ((position_strict hw deg.symm h).ne eq.symm).elim

private theorem position_surj {n : ℕ} (J : Set (Mono n)) (d r : ℕ)
    (hr : r < (standardSlice J d).card) : ∃ v : Mono n, v.deg=d ∧ v ∉ J ∧ position J v=r := by
  classical
  let S := standardSlice J d
  have eq : S.image (position J) = range S.card := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
      obtain ⟨wd,ws⟩ := standard_mem.mp hw
      exact mem_range.mpr (by simpa only [S,← wd] using position_lt ws)
    · rw [card_range,card_image_of_injOn]
      intro u hu v hv eq
      obtain ⟨ud,us⟩ := standard_mem.mp hu
      obtain ⟨vd,vs⟩ := standard_mem.mp hv
      exact position_inj us vs (ud.trans vd.symm) eq
  obtain ⟨v,hv,eq⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr hr)
  exact ⟨v,(standard_mem.mp hv).1,(standard_mem.mp hv).2,eq⟩

private noncomputable def base {n : ℕ} (J : Set (Mono n)) (d : ℕ) :=
  ∑ t ∈ range d, (standardSlice J t).card
private theorem base_step {n : ℕ} (J : Set (Mono n)) (d : ℕ) :
    base J (d+1) = base J d + (standardSlice J d).card := sum_range_succ ..
private theorem base_mono {n : ℕ} (J : Set (Mono n)) : Monotone (base J) :=
  monotone_nat_of_le_succ fun d => (base_step J d).symm ▸ Nat.le_add_right _ _
private noncomputable def index {n : ℕ} (J : Set (Mono n)) (v : Mono n) :=
  base J v.deg + position J v

private theorem index_lt {n : ℕ} {J : Set (Mono n)} {v : Mono n} (hv : v ∉ J) :
    index J v < base J (v.deg+1) := by
  rw [base_step]; exact Nat.add_lt_add_left (position_lt hv) _

private theorem index_earlier {n : ℕ} {J : Set (Mono n)} {v w : Mono n} (hv : v ∉ J)
    (lt : v.deg < w.deg) : index J v < index J w :=
  (index_lt hv).trans_le ((base_mono J lt).trans (Nat.le_add_right _ _))

private theorem index_inj {n : ℕ} {J : Set (Mono n)} {v w : Mono n} (hv : v ∉ J)
    (hw : w ∉ J) (eq : index J v = index J w) : v=w := by
  have deg : v.deg=w.deg := by
    rcases lt_trichotomy v.deg w.deg with h | h | h
    · exact ((index_earlier hv h).ne eq).elim
    · exact h
    · exact ((index_earlier hw h).ne eq.symm).elim
  exact position_inj hv hw deg (by simpa [index,deg] using eq)

private theorem index_surj {n : ℕ} (J : Set (Mono n)) (d i : ℕ) (hi : i<base J (d+1)) :
    ∃ p : Mono n, p.deg ≤ d ∧ p ∉ J ∧ index J p=i := by
  suffices aux : ∀ t, i<base J t → ∃ p : Mono n, p.deg<t ∧ p ∉ J ∧ index J p=i by
    simpa [Nat.lt_succ_iff] using aux (d+1) hi
  intro t
  induction t with
  | zero => simp [base]
  | succ t ih =>
    intro hit
    by_cases prev : i<base J t
    · obtain ⟨p,hp,hs,hr⟩ := ih prev
      exact ⟨p,by omega,hs,hr⟩
    · rw [base_step] at hit
      obtain ⟨p,hp,hs,hr⟩ := position_surj J t (i-base J t) (by omega)
      exact ⟨p,by omega,hs,by unfold index; rw [hp,hr]; omega⟩

/-- Form the next staircase by retaining, in each degree, an initial segment
of the standard lower prefixes ordered by degree and then by grevlex. -/
private noncomputable def liftIdeal {n : ℕ} (J : Set (Mono n)) (H : ℕ → ℕ) : Set (Mono (n+1)) :=
  {v | ¬ (low v ∉ J ∧ index J (low v) < H v.deg)}

private theorem lift_std {n : ℕ} {J : Set (Mono n)} {H} {v : Mono (n+1)} :
    v ∉ liftIdeal J H ↔ low v ∉ J ∧ index J (low v) < H v.deg := by
  classical
  simp [liftIdeal]

private theorem lift_one {n : ℕ} {J : Set (Mono n)} (up : Up J) (ar : AlmostRevlex J)
    (H : ℕ → ℕ) (zero : (standardSlice J 0).card=H 0)
    (diff : ∀ t, (standardSlice J (t+1)).card=H (t+1)-H t) :
    Up (liftIdeal J H) ∧ AlmostRevlex (liftIdeal J H) ∧
      ∀ d, (standardSlice (liftIdeal J H) d).card=H d := by
  classical
  have atZero : base J 1 = H 0 := by simp [base,zero]
  have enough (d) : H d ≤ base J (d+1) := by
    induction d with
    | zero => exact atZero.ge
    | succ d ih => rw [base_step,diff]; omega
  have full {d : ℕ} (hd : (standardSlice J d).Nonempty) : base J (d+1)=H d := by
    induction d with
    | zero => exact atZero
    | succ d ih =>
      obtain ⟨v,hv⟩ := hd
      obtain ⟨vd,vs⟩ := standard_mem.mp hv
      have prev : v.trunc d ∈ standardSlice J d := standard_mem.mpr ⟨by simp [vd],
        fun h => vs (up _ h _ (trunc_le _ _))⟩
      have pos := card_pos.mpr ⟨v,hv⟩
      rw [diff] at pos
      rw [base_step,ih ⟨_,prev⟩,diff]; omega
  have height (e d : ℕ) (le : e ≤ d) (rise : H e < H d) :
      base J (e+1)=H e := by
    by_contra ne
    have empty (t) (ht : e ≤ t) : (standardSlice J t).card=0 := by
      by_contra hn
      obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨wd,ws⟩ := standard_mem.mp hw
      exact ne (full ⟨w.trunc e,standard_mem.mpr ⟨by simp [wd,min_eq_right ht],
        fun h => ws (up _ h _ (trunc_le _ _))⟩⟩)
    have down (i) : H (e+i) ≤ H e := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := empty (e+i+1) (by omega)
        rw [diff] at h
        exact (Nat.sub_eq_zero_iff_le.mp h).trans ih
    have := down (d-e)
    rw [Nat.add_sub_of_le le] at this
    exact rise.not_ge this
  constructor
  · intro v hv w le
    by_contra ws
    obtain ⟨ls,cut⟩ := lift_std.mp ws
    have lle : low v ≤ low w := fun i => le i.castSucc
    have vs : low v ∉ J := fun h => ls (up _ h _ lle)
    apply hv
    refine ⟨vs,?_⟩
    by_cases he : H v.deg < H w.deg
    · rw [← height v.deg w.deg (sum_le_sum fun i _ => le i) he]
      exact (index_lt vs).trans_le (base_mono J (by have := low_deg v; omega))
    · have comp : index J (low v) ≤ index J (low w) := by
        by_cases eq : low v=low w
        · rw [eq]
        · exact (index_earlier vs (degree_lt_of_proper_divisor lle eq)).le
      omega
  constructor
  · intro g hg w deg lt
    by_contra ws
    obtain ⟨sw,cut⟩ := lift_std.mp ws
    by_cases sg : low g ∈ J
    · let b := appendLast (low g) 0
      have bg : b ≤ g := fun i => Fin.lastCases (by simp [appendLast,b]) (fun j => by simp [appendLast,b,low]) i
      have equal := hg.2 b (fun h => h.1 (show low b ∈ J from (low_snoc (low g) 0).symm ▸ sg)) bg
      have gz : g (Fin.last n)=0 := by rw [← equal]; simp [appendLast,b]
      have wz : w (Fin.last n)=0 := Nat.eq_zero_of_le_zero (gz ▸
        last_exponent_le (k := Fin.last n) (inLevel_top g) (inLevel_top w) deg.symm lt)
      have lowEq : (low w).deg=(low g).deg := by have := low_deg g; have := low_deg w; omega
      have llt : dlt (low g) (low w) := by
        obtain ⟨i,hi,above⟩ := (dlt_iff_exists_exp deg.symm).mp lt
        have small : i.val < n := by
          by_contra! h
          obtain rfl : i=Fin.last n := Fin.ext (by simp; omega)
          omega
        exact (dlt_iff_exists_exp lowEq.symm).mpr
          ⟨⟨i,small⟩,hi,fun j hj => above j.castSucc hj⟩
      apply sw (ar _ ⟨sg,?_⟩ _ lowEq llt)
      intro v hv le
      let x := appendLast v 0
      have sub : x ≤ g := fun i => Fin.lastCases (by simp [appendLast,x]) (fun j => by simpa [appendLast,x] using le j) i
      have xg := hg.2 x (fun h => h.1 (show low x ∈ J from (low_snoc v 0).symm ▸ hv)) sub
      simpa [x,low_snoc] using congrArg low xg
    · apply hg.1
      refine ⟨sg,?_⟩
      rw [← deg]
      apply lt_of_le_of_lt _ cut
      have last := last_exponent_le (k := Fin.last n) (inLevel_top g) (inLevel_top w) deg.symm lt
      change w (Fin.last n) ≤ g (Fin.last n) at last
      have d1 := low_deg g
      have d2 := low_deg w
      by_cases less : (low g).deg < (low w).deg
      · exact (index_earlier sg less).le
      · have de : (low g).deg=(low w).deg := by omega
        have leq : w (Fin.last n)=g (Fin.last n) := by omega
        obtain ⟨i,hi,above⟩ := (dlt_iff_exists_exp deg.symm).mp lt
        have small : i.val<n := by
          by_contra! h
          obtain rfl : i=Fin.last n := Fin.ext (by simp; omega)
          omega
        have cmp := position_strict sg de ((dlt_iff_exists_exp de).mpr
          ⟨⟨i,small⟩,hi,fun j hj => above j.castSucc hj⟩)
        unfold index; rw [de]; omega
  · intro d
    let S := standardSlice (liftIdeal J H) d
    let code (v : Mono (n+1)) := index J (low v)
    have im : S.image code = range (H d) := by
      ext i
      constructor
      · intro hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        obtain ⟨vd,vs⟩ := standard_mem.mp hv
        exact mem_range.mpr (vd ▸ (lift_std.mp vs).2)
      · intro hi
        have small := mem_range.mp hi
        obtain ⟨p,le,ps,idx⟩ := index_surj J d i (small.trans_le (enough d))
        let v := appendLast p (d-p.deg)
        have vd : (v : Mono (n+1)).deg=d := (snoc_deg ..).trans (by omega)
        have lp : low v=p := low_snoc ..
        exact mem_image.mpr ⟨v,standard_mem.mpr ⟨vd,lift_std.mpr (by rw [lp,vd,idx]; exact ⟨ps,small⟩)⟩,
          (congrArg (index J) lp).trans idx⟩
    have inj : Set.InjOn code S := by
      intro v hv w hw eq
      obtain ⟨vd,vs⟩ := standard_mem.mp hv
      obtain ⟨wd,ws⟩ := standard_mem.mp hw
      have same := index_inj (lift_std.mp vs).1 (lift_std.mp ws).1 eq
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun same j) i
      have q := congrArg Mono.deg same
      have := low_deg v; have := low_deg w; omega
    simpa [card_image_of_injOn inj] using congrArg Finset.card im

/-- Existence of the square almost-revlex model. Starting in zero variables,
adjoin one variable at a time with the next prescribed Hilbert row. -/
theorem square_exists (s : ℕ) : ∃ A : Set (Mono s), SquareStaircase A := by
  suffices build : ∀ n, n ≤ s → ∃ J : Set (Mono n), Up J ∧ AlmostRevlex J ∧
      ∀ d, (standardSlice J d).card=positiveRow s (s-n) d by
    obtain ⟨A,u,a,c⟩ := build s le_rfl
    exact ⟨A,u,a,fun d => by simpa [row_binomial] using c d⟩
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨∅,by simp [Up],by simp [AlmostRevlex,Minimal],?_⟩
    intro d
    cases d with
    | zero => simp [standardSlice,card_degSlice,row_zero]
    | succ d =>
      have nz : ¬ ∀ t ≤ d+1, 0 < signedCoeff s (s-0) t := by
        intro h; have := h 1 (by omega); simp at this
      have ee : standardSlice (∅ : Set (Mono 0)) (d+1)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hd := (standard_mem.mp hw).1
        simp [Mono.deg] at hd
      rw [ee,card_empty,positiveRow,if_neg nz]
  | succ n ih =>
    intro hn
    obtain ⟨J,up,ar,row⟩ := ih (by omega)
    let k := s-(n+1)
    have ord : s-n=k+1 := by dsimp [k]; omega
    let H := positiveRow s k
    obtain ⟨u,a,c⟩ := lift_one up ar H (by rw [row]; simp [H,row_zero])
      (fun t => by rw [row,ord,row_diff])
    exact ⟨_,u,a,c⟩

end F4Support.SquareMQ.Over
