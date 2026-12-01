import F4Proofs.Finite.Checks.PackedRows
import F4Proofs.Finite.Checks.LongOrders

namespace F4Support.SquareMQ.Packed

/-- Search the increasing part of a row. The exclusive upper endpoint is
returned if no height reaches the target. -/
private def search (f : ℕ → ℕ) (Y : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if Y ≤ f mid then search f Y fuel lo mid else search f Y fuel (mid+1) hi
    else lo

private theorem search_eq {f : ℕ → ℕ} {Y p : ℕ} (fuel lo hi : ℕ)
    (size : hi-lo ≤ fuel) (left : lo ≤ p) (right : p ≤ hi)
    (test : ∀ i, lo ≤ i → i < hi → (Y ≤ f i ↔ p ≤ i)) :
    search f Y fuel lo hi = p := by
  induction fuel generalizing lo hi with
  | zero => simp [search]; omega
  | succ fuel ih =>
    rw [search]
    split
    · dsimp only
      split <;> rename_i side
      · exact ih _ _ (by omega) left ((test _ (by omega) (by omega)).mp side)
          (fun i h₁ h₂ => test i h₁ (by omega))
      · have h := mt (test _ (by omega) (by omega)).mpr side
        exact ih _ _ (by omega) (by omega) right (fun i _ h₂ => test i (by omega) h₂)
    · omega

private def value (w : ℕ) (r : Row) (d : ℕ) :=
  if d ≤ r.top then entry w r d else 0

private def cross (w : ℕ) (r : Row) (D Y : ℕ) :=
  let lo := D-24
  if entry w r lo < Y then search (entry w r) Y (D+1) (lo+1) (D+1)
  else search (entry w r) Y (D+1) 0 lo

private def boundary (w : ℕ) (r : Row) (D e : ℕ) : ℕ × ℕ :=
  let h := value w r e
  let p := cross w r D h
  (p, h - (if p=0 then 0 else value w r (p-1)))

private def rowList (w : ℕ) (r : Row) :=
  (List.range' 0 (r.top+1)).map (entry w r)

private theorem rowList_get (w : ℕ) (r : Row) (d : ℕ) :
    (rowList w r)[d]?.getD 0 = value w r d := by
  by_cases h : d ≤ r.top
  · simp [rowList,value,h]
  · rw [List.getElem?_eq_none (by simp [rowList]; omega)]
    simp [value,h]

private theorem cross_eq {w D : ℕ} {r : Row} (Y : ℕ) (cap : D ≤ r.top)
    (mono : ∀ a b, a ≤ b → b ≤ D → entry w r a ≤ entry w r b) :
    cross w r D Y = scanCrossing (rowList w r) D Y := by
  let xs := (rowList w r).take (D+1)
  let p := xs.findIdx (fun h => decide (Y ≤ h))
  have len : xs.length = D+1 := by simp [xs,rowList,cap]
  have le : p ≤ D+1 := len ▸ xs.findIdx_le_length
  have val (i : ℕ) (hi : i < xs.length) : xs[i] = entry w r i := by
    simp [xs,rowList]
  have test (i : ℕ) (hi : i < D+1) : Y ≤ entry w r i ↔ p ≤ i := by
    have ix : i < xs.length := by omega
    by_cases hit : p < xs.length
    · have spec := (List.findIdx_eq hit).mp (rfl : xs.findIdx _ = p)
      have atP := of_decide_eq_true spec.1
      rw [val] at atP
      constructor
      · intro yi
        by_contra! early
        have h := spec.2 i early
        simp only [decide_eq_false_iff_not] at h
        exact h ((val i ix).symm ▸ yi)
      · intro pi
        exact atP.trans (mono p i pi (by omega))
    · have none : xs.findIdx (fun h => decide (Y ≤ h)) = xs.length := by change p = _; omega
      have all := List.findIdx_eq_length.mp none xs[i] (List.getElem_mem ix)
      simp only [decide_eq_false_iff_not] at all
      rw [val] at all
      omega
  change cross w r D Y = p
  unfold cross
  dsimp only
  split <;> rename_i side
  · have h := (test (D-24) (by omega)).not.mp (Nat.not_le_of_gt side)
    exact search_eq _ _ _ (by omega) (by omega) le (fun i _ hi => test i hi)
  · have h := (test (D-24) (by omega)).mp (by omega)
    exact search_eq _ _ _ (by omega) (Nat.zero_le p) h (fun i _ hi => test i (by omega))


private theorem boundary_eq {w D : ℕ} {r : Row} (e : ℕ) (cap : D ≤ r.top)
    (mono : ∀ a b, a ≤ b → b ≤ D → entry w r a ≤ entry w r b)
    (peak : value w r e ≤ entry w r D) :
    boundary w r D e = rowBoundary (rowList w r) e := by
  let xs := rowList w r
  let Y := value w r e
  let pref := xs.take (D+1)
  have len : pref.length = D+1 := by simp [pref,xs,rowList,cap]
  have hit : pref.findIdx (fun h => decide (Y ≤ h)) < pref.length := by
    apply List.findIdx_lt_length_of_exists
    refine ⟨pref[D]'(by omega),List.getElem_mem _,?_⟩
    simpa [pref,xs,rowList] using peak
  have same : pref.findIdx (fun h => decide (Y ≤ h)) = xs.findIdx (fun h => decide (Y ≤ h)) := by
    conv_rhs => rw [← List.take_append_drop (D+1) xs, List.findIdx_append]
    exact (if_pos hit).symm
  have idx : cross w r D Y = xs.findIdx (fun h => decide (Y ≤ h)) :=
    (cross_eq Y cap mono).trans same
  simp only [boundary,rowBoundary,rowList_get]
  change (_, _) = (_, _)
  simp only [← show Y = value w r e from rfl,idx,xs]

/-- The offset arithmetic is shared by both row representations. Instantiating
the accessors with list operations recovers the original scan by reduction. -/
private def offset (m k D D₂ D₄ a : ℕ) (bd : ℕ → ℕ × ℕ) (crossing : ℕ → ℕ)
    (t10 : ℕ → ℕ → ℕ → Bool) : Option (Sum ℕ T10Alert) :=
  let u := a-2
  let v := a-1
  let T e := e-(bd e).1
  let K e := (bd e).2
  if T v = T u+3 ∧ T a = T v+2 then
    if K v < K u then some (.inl (a-D)) else none
  else if D < u ∧ T v = T u+2 ∧ T a = T v+3 ∧
      (List.range' 1 (u-D)).any (fun b => T (u-b)+5 ≤ T (a-b)) then
    let q := crossing (K u)
    if 2 ≤ q ∧ q ≤ D₂ ∧ t10 (q-1) (K u) (K v) then none
    else some (.inr ⟨m,k,a-D,q,D₄⟩)
  else none

private def packedT10 (w : ℕ) (r : Row) (D₄ s Y Z : ℕ) : Bool :=
  let t := min (s-1) (D₄-1)
  let u := value w r s
  let v := value w r (s-1)
  let a := value w r (t+1)
  let b := value w r t
  decide (0 < s ∧ 0 < D₄ ∧ s ≤ r.top ∧ t+1 ≤ r.top ∧
    0 < Z ∧ 0 < v ∧ 0 < a ∧ 0 < b ∧ b ≤ a ∧
    Z*(u*a*b^2+v*(a+b)*(a-b)^2) ≤ Y*v*a*b^2)

private theorem packedT10_eq (w : ℕ) (r : Row) (D₄ s Y Z : ℕ) :
    packedT10 w r D₄ s Y Z = checkT10Row (rowList w r) D₄ s Y Z := by
  let xs := rowList w r
  have get (i : ℕ) : xs[i]? = if i ≤ r.top then some (value w r i) else none := by
    by_cases hi : i ≤ r.top
    · simp [xs,rowList,value,hi]
    · simp [hi,List.getElem?_eq_none (by simp [xs,rowList]; omega : xs.length ≤ i)]
  by_cases sz : s=0
  · simp [sz,packedT10,checkT10Row]
  by_cases dz : D₄=0
  · simp [dz,packedT10,checkT10Row]
  let t := min (s-1) (D₄-1)
  have ts : t+1 ≤ s := by dsimp [t]; omega
  by_cases cap : s ≤ r.top
  · have read (i) (hi : i ≤ r.top) : xs[i]? = some (value w r i) := by rw [get,if_pos hi]
    simp [packedT10,checkT10Row,sz,dz,← show xs = rowList w r from rfl,← show t = min (s-1) (D₄-1) from rfl,
      read s cap,read (s-1) (by omega),read (t+1) (by omega),read t (by omega),
      cap,show t+1 ≤ r.top by omega, Nat.pos_of_ne_zero sz,Nat.pos_of_ne_zero dz]
  · have bad : xs[s]? = none := by rw [get,if_neg cap]
    simp [packedT10,checkT10Row,sz,dz,cap,← show xs = rowList w r from rfl,bad]

private def orderRow (m : ℕ) : ℕ → Row
  | 0 => initial m
  | k+1 => next (m+1) (orderRow m k)

private theorem orderRow_correct {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (j : Fin m) {k : ℕ} (ord : j.val+k=m) :
    (orderRow m k).top = cutoff J j.val ∧ Represents J j.val (orderRow m k) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    apply next_represents hJ
    · cases k with
      | zero => simpa only [show j.val+1=m by omega, orderRow] using initial_represents hJ
      | succ k =>
        exact (ih ⟨j.val+1,by omega⟩ (by dsimp; omega)).2
    · cases k with
      | zero => have := cutoff_double_le hJ j; change _ ≤ m/2; omega
      | succ k =>
        rw [(ih ⟨j.val+1,by omega⟩ (by dsimp; omega)).1]
        apply (prefix_nonempty_iff_le_cutoff hJ ⟨j.val+1,by omega⟩ _).1
        exact prefix_nonempty_up_level (Nat.le_succ _) ((prefix_nonempty_iff_le_cutoff hJ j _).2 le_rfl)

private theorem order_list {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (j : Fin m) {k : ℕ} (ord : j.val+k=m) :
    rowList (m+1) (orderRow m k) = hilbertRow m k := by
  obtain ⟨top,repr⟩ := orderRow_correct hJ j ord
  rw [rowList,hilbertRow_correct hJ j k ord,top]
  apply List.map_congr_left
  intro i hi
  apply repr.get hJ
  rw [top]
  obtain ⟨_,_,_⟩ := List.mem_range'.mp hi
  omega

private def checkOrder (m k : ℕ) (r prev : Row) (D₂ D₄ : ℕ) :=
  let D := prev.top
  let ids := List.range' (D+2) (r.top+1-(D+2))
  let f a := offset m k D D₂ D₄ a (boundary (m+1) r D)
    (cross (m+1) prev D₂) (packedT10 (m+1) prev D₄)
  (ids.filterMap f).all recordedFailure

private theorem checkOrder_eq {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : ℕ} (hk : 0 < k) (room : k+4 ≤ m) :
    checkOrder m k (orderRow m k) (orderRow m (k+1)) (orderRow m (k+2)).top
      (orderRow m (k+4)).top = (rankRowFailures m k).all recordedFailure := by
  let j (a : ℕ) (ha : a ≤ 4) : Fin m := ⟨m-(k+a),by omega⟩
  have ord (a : ℕ) (ha : a ≤ 4) : (j a ha).val+(k+a)=m := by dsimp [j]; omega
  have repr (a : ℕ) (ha : a ≤ 4) := (orderRow_correct hJ _ (ord a ha)).2
  have top (a : ℕ) (ha : a ≤ 4) := (orderRow_correct hJ _ (ord a ha)).1
  have rows (a : ℕ) (ha : a ≤ 4) := order_list hJ _ (ord a ha)
  let D := (orderRow m (k+1)).top
  let D₂ := (orderRow m (k+2)).top
  have adj (a : ℕ) (ha : a < 4) : (j (a+1) (by omega)).val+1=(j a (by omega)).val := by dsimp [j]; omega
  have cap (a : ℕ) (ha : a < 4) : (orderRow m (k+(a+1))).top ≤ (orderRow m (k+a)).top := by
    rw [top _ (by omega),top _ (by omega)]
    apply (prefix_nonempty_iff_le_cutoff hJ (j a (by omega)) _).1
    exact prefix_nonempty_up_level (by dsimp [j]; omega)
      ((prefix_nonempty_iff_le_cutoff hJ (j (a+1) (by omega)) _).2 le_rfl)
  have mono (a : ℕ) (ha : a < 4) (u v : ℕ) (uv : u ≤ v) (vd : v ≤ (orderRow m (k+(a+1))).top) :
      entry (m+1) (orderRow m (k+a)) u ≤ entry (m+1) (orderRow m (k+a)) v := by
    rw [(repr a (by omega)).get hJ (uv.trans (vd.trans (cap a ha))),
      (repr a (by omega)).get hJ (vd.trans (cap a ha)), ← adj a ha]
    apply prefix_height_le_of_lower_nonempty hJ uv
      ((prefix_nonempty_iff_le_cutoff hJ (j (a+1) (by omega)) v).2 _)
    rwa [← top (a+1) (by omega)]
  have bound_eq (e : ℕ) : boundary (m+1) (orderRow m k) D e =
      rowBoundary (rowList (m+1) (orderRow m k)) e := by
    apply boundary_eq e (cap 0 (by decide)) (mono 0 (by decide))
    unfold value
    split
    · rename_i he
      rw [(repr 0 (by decide)).get hJ he,(repr 0 (by decide)).get hJ (cap 0 (by decide))]
      rw [← adj 0 (by decide)]
      have pk := prefixHeight_le_peak hJ (j := (j 1 (by decide)).val) (j 1 (by decide)).isLt e
      dsimp [D]; rw [top 1 (by decide)]
      unfold prefixHeight at pk
      exact_mod_cast pk
    · exact Nat.zero_le _
  have find_eq := fun Y => cross_eq Y (cap 1 (by decide)) (mono 1 (by decide))
  have base : rowList (m+1) (orderRow m k) = hilbertRow m k := rows 0 (by decide)
  have length (r : Row) : (rowList (m+1) r).length = r.top+1 := by simp [rowList]
  have bd : boundary (m+1) (orderRow m k) D = rowBoundary (rowList (m+1) (orderRow m k)) :=
    funext bound_eq
  have cr : cross (m+1) (orderRow m (k+1)) D₂ =
      scanCrossing (rowList (m+1) (orderRow m (k+1))) D₂ := funext find_eq
  have test : packedT10 (m+1) (orderRow m (k+1)) (orderRow m (k+4)).top =
      checkT10Row (rowList (m+1) (orderRow m (k+1))) (orderRow m (k+4)).top := by
    funext; apply packedT10_eq
  dsimp only [D,D₂] at bd cr
  simp only [checkOrder,rankRowFailures,rankFailuresFromRows,← base,← rows 1 (by decide),
    ← rows 2 (by decide),← rows 4 (by decide), length,Nat.add_one_sub_one,bd,cr,test]
  rfl

/-- The cutoffs decrease with order. Once the necessary three-degree span
inequality fails, every later order is also too short. -/
private theorem later_long {m a k D : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (hk : 0 < k) (ka : k ≤ a) (i : Fin m) (ord : i.val+1+a=m)
    (bound : cutoff J i.val ≤ D) (span : cutoff J i.val+3 ≤ cutoff J (i.val+1)) :
    ¬ (D+1)*(D+2) ≤ 2*k*(m-k+D+1)+2*m := by
  let d : ℤ := cutoff J i.val
  have hi : i.val+1<m := by omega
  have peak : (2:ℤ)*a+1 ≤ d := by
    dsimp [d]; exact_mod_cast peak_lower_of_span hJ i ord
      ((prefix_nonempty_iff_le_cutoff hJ (⟨i.val+1,hi⟩ : Fin m) _).2 (by
        change cutoff J i.val+2 ≤ cutoff J (i.val+1); omega))
  have half : 2*d ≤ m := by dsimp [d]; exact_mod_cast cutoff_double_le hJ i
  have gain := long_span_inequality hJ i ord hi span
  change (d+2)*((m:ℤ)+a-d-1) < ((m:ℤ)-a)*(d-2*a) at gain
  have ak : (k:ℤ) ≤ a := by exact_mod_cast ka
  have db : d ≤ D := by dsimp [d]; exact_mod_cast bound
  intro stop
  have cast := (Int.ofNat_le).mpr stop
  push_cast [Nat.cast_sub (by omega : k ≤ m)] at cast
  nlinarith only [gain,cast,
    mul_nonneg (sub_nonneg.mpr ak) (show 0 ≤ (m:ℤ)-k-a+d+1 by omega),
    mul_nonneg (sub_nonneg.mpr db) (show 0 ≤ (D:ℤ)+d+3-2*k by omega)]

/-- A row of span at most two cannot trigger Configuration II.
The remaining rows check both configurations with the integer scan. -/
private def window (m : ℕ) : ℕ → ℕ → Row → Bool
  | 0, _, _ => true
  | len+1, k, r =>
    let s := next (m+1) r
    let t := next (m+1) s
    if (s.top+1)*(s.top+2) ≤ 2*k*(m-k+s.top+1)+2*m then true else
    (r.top < s.top+3 || checkOrder m k r s t.top (next (m+1) (next (m+1) t)).top) &&
      window m len (k+1) s

def check (m : ℕ) : Bool := window m ((m-1)/11) 1 (next (m+1) (initial m))

private theorem window_sound {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (len k : ℕ) (hk : 0 < k) (room : k+len+3 ≤ m)
    (ok : window m len k (orderRow m k) = true)
    {a : ℕ} (lo : k ≤ a) (hi : a < k+len)
    (span : (orderRow m (a+1)).top+3 ≤ (orderRow m a).top) :
    (rankRowFailures m a).all recordedFailure = true := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    let j : Fin m := ⟨m-(a+1),by omega⟩
    let l : Fin m := ⟨m-(k+1),by omega⟩
    have tl := (orderRow_correct hJ l (k := k+1) (by dsimp [l]; omega)).1
    have tj := (orderRow_correct hJ j (k := a+1) (by dsimp [j]; omega)).1
    have oa : j.val+1+a=m := by dsimp [j]; omega
    have ta := (orderRow_correct hJ (⟨j.val+1,by omega⟩ : Fin m) oa).1
    have cap : cutoff J j.val ≤ (orderRow m (k+1)).top := by
      rw [tl]
      apply (prefix_nonempty_iff_le_cutoff hJ l _).1
      exact prefix_nonempty_up_level (by dsimp [j,l]; omega)
        ((prefix_nonempty_iff_le_cutoff hJ j _).2 le_rfl)
    have live : cutoff J j.val+3 ≤ cutoff J (j.val+1) := by rwa [tj,ta] at span
    have more := later_long hJ hk lo j oa cap live
    simp only [window,show next (m+1) (orderRow m k) = orderRow m (k+1) from rfl,
      if_neg more, Bool.and_eq_true] at ok
    by_cases eq : a=k
    · subst a
      have pass := ok.1
      change (decide ((orderRow m k).top < (orderRow m (k+1)).top+3) || _) = true at pass
      rw [decide_eq_false (by omega),Bool.false_or] at pass
      exact (checkOrder_eq hJ hk (by omega)).symm.trans pass
    · exact ih (k+1) (by omega) (by omega) ok.2 (by omega) (by omega)

/-- A successful numerical check supplies the exceptional ranks on every
eligible row. These ranks also control each individual reachable monomial. -/
theorem ranks_of_check {n k : ℕ} (hm : 7 ≤ n+1) {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (ok : check (n+1) = true)
    (i : Fin (n+1)) (hk : 0 < k) (ord : i.val+1+k=n+1)
    (span : cutoff J i.val+2 ≤ cutoff J (i.val+1)) {r : ℕ → ℝ}
    (R : MirrorRootSystem (n+1) k r) {p : ℝ} (P : HeightPeak (smoothHeight (n+1) k) (r 0) p) :
    ExceptionalRanks J i (mirrorRowError J i (mirrorDisplacement R hk P)) := by
  by_cases long : cutoff J i.val+3 ≤ cutoff J (i.val+1)
  · have bound := codimension_of_long_span hJ i ord (by omega) long
    have prev := (orderRow_correct hJ i (k := k+1) (by omega)).1
    have cur := (orderRow_correct hJ (⟨i.val+1,by omega⟩ : Fin (n+1)) ord).1
    have pass := window_sound hJ ((n+1-1)/11) 1 (by decide) (by omega) ok (a := k)
      (by omega) (by omega) (by rwa [prev,cur])
    apply exceptionalRanks_of_recorded_scan hJ i hk ord span R P
    exact fun t ht => (recordedFailure_spec t).mp (List.all_eq_true.mp pass t ht)
  · constructor
    · intro z y a hz yz ay cap one two za ay' _
      exact configOne_keep_of_steps hJ i hk ord span R P hz yz ay cap one two (za.trans ay')
    · intro y z a b hy zy az cap
      omega

theorem width_of_check {m : ℕ} (hm : 7 ≤ m) {J : Set (Mono m)}
    (hJ : SquareStaircase J) (ok : check m = true) (d : ℕ) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  obtain _ | n := m
  · omega
  apply width_of_exceptional_ranks_at (by omega) hJ _ d
  intro i k hk ord span r R p P
  exact ranks_of_check hm hJ ok i hk ord span R P

/-- A closed interval of kernel-certified numerical checks. -/
def Checked (lo hi : ℕ) : Prop := ∀ m, lo ≤ m → m ≤ hi → check m = true

theorem Checked.join {lo mid hi : ℕ} (left : Checked lo mid) (right : Checked (mid+1) hi) :
    Checked lo hi := by
  intro m h₁ h₂
  by_cases h : m ≤ mid
  · exact left m h₁ h
  · exact right m (by omega) h₂

end F4Support.SquareMQ.Packed
