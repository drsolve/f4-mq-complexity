import F4Proofs.Closure.WitnessClosure
import F4Proofs.Finite.Checks.AlertCertificate

namespace F4Support.SquareMQ

/-- The first rising-branch entry reaching Y, with D₂+1 as the sentinel
when the entire search interval falls short. -/
def scanCrossing (prev : List ℕ) (D₂ Y : ℕ) :=
  (prev.take (D₂+1)).findIdx (fun h => Y ≤ h)

private def scanOffset (m k D D₂ D₄ a : ℕ) (prev : List ℕ) (T K : ℕ → ℕ) :
    Option (Sum ℕ T10Alert) :=
  let u := a-2
  let v := a-1
  if T v = T u+3 ∧ T a = T v+2 then
    if K v < K u then some (.inl (a-D)) else none
  else if D < u ∧ T v = T u+2 ∧ T a = T v+3 ∧
      (List.range' 1 (u-D)).any (fun b => T (u-b)+5 ≤ T (a-b)) then
    let q := scanCrossing prev D₂ (K u)
    if 2 ≤ q ∧ q ≤ D₂ ∧ checkT10Row prev D₄ (q-1) (K u) (K v) then none
    else some (.inr ⟨m,k,a-D,q,D₄⟩)
  else none

/-- Scan a row with its predecessor and the two cutoff indices used by T10. -/
def rankFailuresFromRows (m k : ℕ) (row prev : List ℕ) (D₂ D₄ : ℕ) :
    List (Sum ℕ T10Alert) :=
  let D := prev.length-1
  let indices := List.range' (D+2) (row.length-(D+2))
  indices.filterMap (fun a => scanOffset m k D D₂ D₄ a prev
    (fun e => e-(rowBoundary row e).1) (fun e => (rowBoundary row e).2))

/-- Reconstruct one row of the finite L2 scan. Config I failures give
their offsets, and Config II failures give the five certificate fields.
The enumeration includes the offset-two endpoint. -/
def rankRowFailures (m k : ℕ) : List (Sum ℕ T10Alert) :=
  rankFailuresFromRows m k (hilbertRow m k) (hilbertRow m (k+1))
    ((hilbertRow m (k+2)).length-1) ((hilbertRow m (k+4)).length-1)

private theorem row_length {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {k : ℕ} (ord : i.val+k=m) :
    (hilbertRow m k).length = cutoff J i.val+1 := by simp [hilbertRow_correct hJ i k ord]

private theorem crossing_heights {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (i : Fin m) {k D₂ Y : ℕ} (ord : i.val+k=m) (room : D₂ ≤ cutoff J i.val)
    (q : ℕ) (eq : q = scanCrossing (hilbertRow m k) D₂ Y) (lo : 2 ≤ q) (hi : q ≤ D₂) :
    prefixHeight J i.val (q-1) < Y ∧ (Y:ℝ) ≤ prefixHeight J i.val q := by
  let xs := (hilbertRow m k).take (D₂+1)
  have len : xs.length = D₂+1 := by simp [xs, row_length hJ i ord, room]
  have idx : xs.findIdx (fun h => decide (Y ≤ h))=q := eq.symm
  have spec := (List.findIdx_eq (by rw [len]; omega : q < xs.length)).mp idx
  have entry (u : ℕ) (hu : u < xs.length) : xs[u] = (prefixSlice J i.val u).card := by
    simp [xs,hilbertRow_correct hJ i k ord]
  have found := of_decide_eq_true spec.1
  have prev := spec.2 (q-1) (by omega)
  simp only [decide_eq_false_iff_not,not_le] at prev
  rw [entry] at prev found
  unfold prefixHeight
  exact ⟨by exact_mod_cast prev,by exact_mod_cast found⟩

/-- Every genuine trigger occurs in the scan. Its actual b is one of the
tested drops. A failed T10 comparison reports the computed crossing. -/
theorem exceptionalRanks_of_rankScan {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (i : Fin (n+1)) (hi : i.val+1<n+1) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    (κ : ℕ → ℝ)
    (one : ∀ A, Sum.inl A ∈ rankRowFailures (n+1) (n+1-(i.val+1)) → False)
    (two : ∀ y z a b q, cutoff J i.val < y → z=y+1 → a=z+1 → a ≤ cutoff J (i.val+1) →
      thresholdAt J i z=thresholdAt J i y+2 → thresholdAt J i a=thresholdAt J i z+3 →
      κ z < κ a → κ a < κ y → (1:ℝ)/2 < κ y-κ z → 0 < b → b ≤ y-cutoff J i.val →
      mirrorTrigger (thresholdAt J i) κ y a b →
      Sum.inr ⟨n+1,n+1-(i.val+1),a-cutoff J i.val,q,cutoff J (i.val-3)⟩ ∈
        rankRowFailures (n+1) (n+1-(i.val+1)) →
      ConfigTwoCertificate J i y z) : ExceptionalRanks J i κ := by
  let m := n+1
  let k := m-(i.val+1)
  let E := cutoff J (i.val+1)
  let D := cutoff J i.val
  let D₂ := cutoff J (i.val-1)
  let D₄ := cutoff J (i.val-3)
  let prev := hilbertRow m (k+1)
  let T := fun e => e-(hilbertBoundary m k e).1
  let K := fun e => (hilbertBoundary m k e).2
  have deep := (t10_prefix_indices hJ hi span).1
  have tval (e : ℕ) (he : e ≤ E) : T e=thresholdAt J i e :=
    congrArg (fun p : ℕ × ℕ => e-p.1) (hilbertBoundary_correct hJ i hi e he)
  have kval (e : ℕ) (he : e ≤ E) : K e=keepAt J i e :=
    congrArg Prod.snd (hilbertBoundary_correct hJ i hi e he)
  have ord : i.val+(k+1)=m := by dsimp [m,k]; omega
  have len := row_length hJ (⟨i.val+1,hi⟩ : Fin (n+1)) (k := k) (by dsimp [k,m]; omega)
  have len₁ := row_length hJ i ord
  have len₂ := row_length hJ (⟨i.val-1,by omega⟩ : Fin (n+1)) (k := k+2) (by dsimp; omega)
  have len₄ := row_length hJ (⟨i.val-3,by omega⟩ : Fin (n+1)) (k := k+4) (by dsimp; omega)
  have emits (a : ℕ) (low : D+2 ≤ a) (cap : a ≤ E) {alert}
      (hit : scanOffset m k D D₂ D₄ a prev T K = some alert) : alert ∈ rankRowFailures m k := by
    dsimp only [rankRowFailures,rankFailuresFromRows,m]
    rw [len,len₁,len₂,len₄]
    apply List.mem_filterMap.mpr
    refine ⟨a,List.mem_range'.mpr ⟨a-(D+2),?_,?_⟩,?_⟩
    · change _ < E+1-(D+1-1+2); omega
    · change a=D+1-1+2+1*(a-(D+2)); omega
    · simpa only [Nat.add_one_sub_one,m,D,D₂,D₄,prev,T,K,hilbertBoundary] using hit
  constructor
  · intro z y a hz yz ay cap first last _ _ _
    by_contra! bad
    apply one (a-D) (emits a (by dsimp [D]; omega) cap ?_)
    have eq₁ : a-1=y := by omega
    have eq₂ : a-2=z := by omega
    simp only [scanOffset,eq₁,eq₂,tval y (by omega),tval z (by omega),tval a cap,first,last,
      and_self,if_true,kval y (by omega),kval z (by omega),bad]
  · intro y z a b hy zy az cap first last err order gap hb by' trig
    let q := scanCrossing prev D₂ (K y)
    have flag : (List.range' 1 (y-D)).any (fun s => decide (T (y-s)+5 ≤ T (a-s))) = true := by
      apply List.any_eq_true.mpr
      refine ⟨b,List.mem_range'.mpr ⟨b-1,by dsimp [D]; omega,by omega⟩,decide_eq_true ?_⟩
      rw [tval _ (by dsimp [E]; omega),tval _ (by dsimp [E]; omega)]
      rcases trig with h | ⟨h,_⟩ <;> unfold chordDefect at h <;> omega
    by_cases ok : 2 ≤ q ∧ q ≤ D₂ ∧ checkT10Row prev D₄ (q-1) (K y) (K z)=true
    · obtain ⟨hq,cq,check⟩ := ok
      have mono : D₂ ≤ D := (prefix_nonempty_iff_le_cutoff hJ i D₂).mp
        (prefix_nonempty_up_level (Nat.sub_le _ _) ((prefix_nonempty_iff_le_cutoff hJ
          ⟨i.val-1,by omega⟩ D₂).mpr le_rfl))
      obtain ⟨left,right⟩ := crossing_heights hJ i ord mono q rfl hq cq
      rw [kval y (by omega)] at left right check
      rw [kval z (by omega)] at check
      change checkT10Row (hilbertRow m (k+1)) (cutoff J (i.val-3)) _ _ _ = true at check
      rw [show k+1=m-i.val by omega] at check
      exact Or.inl ⟨q,hq,cq,left,right,fun u hu =>
        (checkT10Row_sound hJ hi span (by omega : 1 ≤ q-1) (by omega : q-1 ≤ cutoff J (i.val-1))
          check u hu).le⟩
    · apply two y z a b q hy zy az cap first last err order gap hb by' trig
      apply emits a (by dsimp [D]; omega) cap
      have notOne : T z ≠ T y+3 := by rw [tval z (by omega),tval y (by omega),first]; omega
      have pattern : D < y ∧ T z=T y+2 ∧ T a=T z+3 := by
        simp only [tval z (by omega),tval y (by omega),tval a cap]; exact ⟨hy,first,last⟩
      simp only [scanOffset,show a-2=y by omega,show a-1=z by omega,notOne,false_and,if_false]
      simp only [pattern.1,pattern.2.1,pattern.2.2,flag,and_self,if_true]
      exact if_neg ok

theorem exceptionalRanks_of_empty_scan {n : ℕ} {J : Set (Mono (n+1))} (hJ : SquareStaircase J)
    (i : Fin (n+1)) (hi : i.val+1<n+1) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    (empty : rankRowFailures (n+1) (n+1-(i.val+1)) = []) (κ : ℕ → ℝ) : ExceptionalRanks J i κ :=
  exceptionalRanks_of_rankScan hJ i hi span κ (by simp only [empty,List.not_mem_nil,false_implies,implies_true]) (by
    intros
    simp_all only [List.not_mem_nil])

end F4Support.SquareMQ
