import F4Proofs.Ranks.ExponentPairs
import F4Proofs.Ranks.DivisorCertificate
import F4Proofs.Hilbert.LongSpan

namespace F4Support.SquareMQ
open Mono

private def pairEntry (xs : List (ℕ × ℕ)) (w : ℕ) := xs[w]?.getD (0,0)

/-- Check a proposed list of lexicographic bounds. The boundary pairs are
    computed once per offset, then reused for every head and drop. -/
def checkPairTable (s : ℕ) (S G : ℕ → ℕ × ℕ) (bs : List (ℕ × ℕ)) : Bool :=
  let B := pairEntry bs
  let ws := List.range (s+1)
  let tails := ws.map S
  let heads := ws.map G
  decide (B 0 = (0,0)) && ws.all fun a =>
    decide (ExpPairLE (B a) (pairEntry tails a)) &&
    (List.range a).all (fun x => decide (ExpPairLE (B x) ((B a).1,0))) &&
    (List.range' 1 (a-1)).all fun y =>
      let c := a-y+2
      let g := pairEntry heads y
      (List.range (c+1)).all fun u =>
        if ExpPairLE (B a) (g.1+u,g.2+(c-u)) then
          decide (c-u ≤ 2) && (List.range' 1 (a-1)).all fun b =>
            let t := pairEntry tails (y-b)
            decide (ExpPairLE (B (a-b)) (t.1+u,t.2))
        else true

theorem checkPairTable_sound {s : ℕ} {S G : ℕ → ℕ × ℕ} {bs : List (ℕ × ℕ)}
    (ok : checkPairTable s S G bs = true) : ExponentPairRow s S G (pairEntry bs) := by
  have entry (f : ℕ → ℕ × ℕ) (w : ℕ) (hw : w ≤ s) :
      pairEntry ((List.range (s+1)).map f) w = f w := by
    simp [pairEntry, List.getElem?_map, List.getElem?_range (show w < s+1 by omega)]
  have mem {v a : ℕ} (pv : 0 < v) (va : v < a) : v ∈ List.range' 1 (a-1) :=
    List.mem_range'.mpr ⟨v-1,by omega,by omega⟩
  simp only [checkPairTable, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq] at ok
  refine ⟨ok.1, fun a ha => ?_, fun x a hx ha => (ok.2 a ha).1.2 x hx, ?_⟩
  · simpa only [entry S a ha] using (ok.2 a ha).1.1
  · intro y a u hy hya ha hu feasible
    have h := (ok.2 a ha).2 y (mem hy hya) u hu
    rw [entry G y (by omega), if_pos feasible] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun b hb hba => by simpa only [entry S (y-b) (by omega)] using h.2 b (mem hb hba)⟩

def checkExponentPairs (m k : ℕ) (bs : List (ℕ × ℕ)) : Bool :=
  let D := (hilbertRow m (k+1)).length-1
  let s := (hilbertRow m k).length-1-D
  checkPairTable s (fun w => offsetExpPair m k D w false) (fun w => offsetExpPair m k D w true) bs

/-- A scalar divisor certificate is also a pair certificate with second
    component zero. Thus only prefixes that need refinement pay for decoding. -/
private theorem pairRow_of_scalar {s : ℕ} {T B : ℕ → ℕ} {S G : ℕ → ℕ × ℕ}
    (R : CompressedDivisorRow s T B) (st : ∀ w ≤ s, (S w).1 = T w)
    (gt : ∀ w ≤ s, (G w).1 = T w) : ExponentPairRow s S G (fun a => (B a,0)) := by
  refine ⟨by simp [R.zero], fun a ha => ⟨(R.below a ha).trans_eq (st a ha).symm, by simp⟩,
    fun x a hx ha => ⟨R.mono x a hx.le ha,by simp⟩, ?_⟩
  intro y a u hy hya ha hu feas
  have hw := feas.1
  simp only [gt y (by omega)] at hw
  have comp := R.compress y a hy hya ha
  refine ⟨by omega, fun b _ _ => ?_⟩
  have move := R.move y a (min b y) hy hya ha (min_le_right _ _) (by omega)
  have mono := R.mono (a-b) (a-min b y) (by omega) (by omega)
  have same : y-min b y = y-b := by omega
  rw [same] at move
  constructor
  · rw [st _ (by omega)]
    dsimp only at *
    omega
  · simp

/-- For span at most two the sole possible compression comparison is
    at (a,y)=(2,1). After any positive drop the bound is zero. -/
private theorem scalar_of_short_span {s : ℕ} (hs : s ≤ 2) (T : ℕ → ℕ)
    (rise : 2 ≤ s → T 1 + 1 ≤ T 2) : ∃ B, CompressedDivisorRow s T B := by
  let B (a : ℕ) := if a=2 then T 2 else 0
  refine ⟨B, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro a _; by_cases h : a=2 <;> simp [B,h]
  · intro x a hxa ha
    by_cases h : x=2
    · have eq : a=2 := by omega
      simp [B,h,eq]
    · simp [B,h]
  · intro y a b hy hya ha hb _
    have eq : a=2 := by omega
    have ey : y=1 := by omega
    subst a; subst y
    by_cases eb : b=0
    · simp only [eb,Nat.sub_zero]; omega
    · have : b=1 := by omega
      simp [B,this]
  · intro y a hy hya ha
    have eq : a=2 := by omega
    have ey : y=1 := by omega
    simpa [B,eq,ey] using rise (by omega)

private theorem proper_prefix_bound {n d : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) {v : Mono (n+1)} (hr : Reach J d v) {j : ℕ} (hj : j < n+1) :
    prefixDegree v j ≤ d-(2*(d-2)-(n+1)) := by
  have last := prefix_at_successor v (Fin.last n)
  change prefixDegree v (n+1) = prefixDegree v n + v (Fin.last n) at last
  rw [prefix_full (inLevel_top v), reach_degree hr] at last
  have le := prefix_mono v (show j ≤ n by omega)
  have power := reach_last_power hJ hr
  omega

/-- At a fixed degree, a proper row needs a certificate only if an offset
    of at least three fits under both the Hilbert cutoff and the degree
    remaining after the common last-variable power. -/
theorem width_of_relevant_prefix_checks {m : ℕ} (hm : 2 ≤ m) (d : ℕ) (hd : 2 ≤ d)
    (checks : ∀ k, 0 < k → 11*k < m → 4 ≤ (dimensionThresholds m k).length →
      (hilbertRow m (k+1)).length+4 ≤ d-(2*(d-2)-m) →
      HasDivisorRow m k ∨ ∃ bs, checkExponentPairs m k bs = true)
    {J : Set (Mono m)} (hJ : SquareStaircase J) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m := by
  classical
  obtain _ | n := m
  · omega
  by_cases eq : d = 2
  · subst d; exact width_quadrics J hm
  let r := d-(2*(d-2)-(n+1))
  let D (i : Fin (n+1)) := cutoff J i.val
  let s (i : Fin (n+1)) := cutoff J (i.val+1)-D i
  let p (i : Fin (n+1)) := min (s i) (r-2-D i)
  let k (i : Fin (n+1)) := n+1-(i.val+1)
  let E (i : Fin (n+1)) (head : Bool) (w : ℕ) := offsetExpPair (n+1) (k i) (D i) w head
  have fits (i : Fin (n+1)) : p i ≤ s i := min_le_left _ _
  have cert (i : Fin (n+1)) (hi : i.val+1 < n+1) :
      ∃ B, ExponentPairRow (p i) (E i false) (E i true) B := by
    obtain ⟨len,val⟩ := threshold_table_spec hJ i hi
    change (dimensionThresholds (n+1) (k i)).length = s i+1 at len
    have first (head : Bool) (w : ℕ) (hw : w ≤ p i) :
        (E i head w).1 = rowEntry (dimensionThresholds (n+1) (k i)) w := by
      rw [val w (hw.trans (fits i))]
      by_cases zero : w = 0
      · simp [E,offsetExpPair,offsetThreshold,zero]
      · have span := hw.trans (fits i)
        have cap : cutoff J i.val+w ≤ cutoff J (i.val+1) := by dsimp [s,D] at span; omega
        simp only [E, D, k, offsetExpPair, offsetThreshold, if_neg zero, boundaryExpPair,
          hilbertBoundary_correct hJ i hi _ cap, thresholdAt]
    by_cases short : p i ≤ 2
    · obtain ⟨B,R⟩ := scalar_of_short_span short (rowEntry (dimensionThresholds (n+1) (k i))) (by
        intro two
        have span := two.trans (fits i)
        have alive := (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ (cutoff J i.val+2)).2
          (by change _ ≤ cutoff J (i.val+1); dsimp [s,D] at span; omega)
        have rise := threshold_rise hJ i (y := cutoff J i.val+1) (by omega) (by omega) alive
        rw [val 1 ((by decide : 1 ≤ 2).trans span), val 2 span]
        simp only [offsetThreshold,Nat.reduceEqDiff,if_false]
        omega)
      exact ⟨_,pairRow_of_scalar R (first false) (first true)⟩
    have ord : i.val+1+k i = n+1 := by dsimp [k]; omega
    have span : cutoff J i.val+3 ≤ cutoff J (i.val+1) := by
      have le := fits i; dsimp [s,D] at le; omega
    have lower := hilbertRow_correct hJ i (k i+1) (by omega)
    have dlen : (hilbertRow (n+1) (k i+1)).length = D i+1 := by simp [lower,D]
    have rem : D i+5 ≤ r := by have := min_le_right (s i) (r-2-D i); change p i ≤ _ at this; omega
    rcases checks (k i) (by omega) (codimension_of_long_span hJ i ord hi span)
      (by have := fits i; omega) (by rw [dlen]; exact rem) with ⟨B,R⟩ | ⟨bs,ok⟩
    · rw [len,Nat.add_sub_cancel] at R
      have R' : CompressedDivisorRow (p i) _ B :=
        ⟨⟨R.zero, fun a ha => R.below a (ha.trans (fits i)),
          fun x a hx ha => R.mono x a hx (ha.trans (fits i)),
          fun y a b hy hya ha => R.move y a b hy hya (ha.trans (fits i))⟩,
          fun y a hy hya ha => R.compress y a hy hya (ha.trans (fits i))⟩
      exact ⟨_,pairRow_of_scalar R' (first false) (first true)⟩
    · have row := hilbertRow_correct hJ (⟨i.val+1,hi⟩ : Fin (n+1)) (k i) ord
      have ulen : (hilbertRow (n+1) (k i)).length = cutoff J (i.val+1)+1 := by simp [row]
      simp only [checkExponentPairs,ulen,dlen,Nat.add_sub_cancel] at ok
      have R := checkPairTable_sound ok
      exact ⟨_, R.zero, fun a ha => R.seed a (ha.trans (fits i)),
        fun x a hx ha => R.drop x a hx (ha.trans (fits i)),
        fun y a u hy hya ha => R.feasible y a u hy hya (ha.trans (fits i))⟩
  let B (i : Fin (n+1)) := if h : i.val+1 < n+1 then (cert i h).choose else fun _ => (0,0)
  apply width_of_reach_envelope hJ hd
  intro M hr
  apply reach_envelope_of_capped_exp_pairs hJ (by omega) p (fun i _ => fits i) _ B _ hr
  · intro v hv env i hi
    have bound := proper_prefix_bound hJ hv hi
    have cap := env (i.val+1) hi
    dsimp [p,s,D,r]; omega
  · intro i _ hi
    simpa only [B,dif_pos hi] using (cert i hi).choose_spec

/-- In every dimension the remaining numerical checks involve only spans
    of at least three and codimensions k with 11*k < m. -/
theorem width_of_long_prefix_checks {m : ℕ} (hm : 2 ≤ m)
    (checks : ∀ k, 0 < k → 11*k < m → 4 ≤ (dimensionThresholds m k).length →
      HasDivisorRow m k ∨ ∃ bs, checkExponentPairs m k bs = true)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) (hd : 2 ≤ d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m :=
  width_of_relevant_prefix_checks hm d hd (fun k hk hkm len _ => checks k hk hkm len) hJ

/-- Scalar and two-exponent certificates can be mixed independently across
    a dimension's proper prefixes. All inputs are computed from Hilbert rows. -/
theorem width_of_exponent_pair_checks {m : ℕ} (hm : 2 ≤ m)
    (checks : ∀ k, 0 < k → k+1 < m →
      HasDivisorRow m k ∨ ∃ bs, checkExponentPairs m k bs = true)
    {J : Set (Mono m)} (hJ : SquareStaircase J) (d : ℕ) (hd : 2 ≤ d) :
    (reachableSlice J d).card < (m+1).choose 2 * 2^m :=
  width_of_long_prefix_checks hm (fun k hk hkm _ => checks k hk (by omega)) hJ d hd

end F4Support.SquareMQ
