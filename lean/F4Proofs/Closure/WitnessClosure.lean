import F4Proofs.Ranks.ConfigTwoRank
import F4Proofs.Closure.WitnessComparison
import F4Proofs.Closure.Defect
import F4Proofs.Closure.MirrorSteps

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical

variable {n : ℕ} {J : Set (Mono (n+1))}

/-- Either the ratio bound (6.1b), or a direct strict comparison between
the extremal boundary witness and the least possible head. -/
def ConfigTwoCertificate (J : Set (Mono (n+1))) (i : Fin (n+1)) (y z : ℕ) : Prop :=
  (∃ q, 2 ≤ q ∧ q ≤ cutoff J (i.val-1) ∧ prefixHeight J i.val (q-1) < keepAt J i y ∧
    (keepAt J i y : ℝ) ≤ prefixHeight J i.val q ∧
    ∀ r ≤ min (q-1) (cutoff J (i.val-2)), clippedRankRatio J (i.val-3) (q-1) r ≤
      (keepAt J i y : ℝ)/keepAt J i z) ∨ checkBoundaryPair n i.val y z 0 1 = true

/-- The two numerical conclusions (6.1a,b). All indices are degrees, so
the left endpoint in the trigger is y-b ≥ D. The crossing is given by its
two defining inequalities on the preceding Hilbert row. -/
structure ExceptionalRanks (J : Set (Mono (n+1))) (i : Fin (n+1)) (κ : ℕ → ℝ) : Prop where
  one : ∀ z y a, cutoff J i.val ≤ z → y=z+1 → a=y+1 → a ≤ cutoff J (i.val+1) →
    thresholdAt J i y = thresholdAt J i z + 3 → thresholdAt J i a = thresholdAt J i y + 2 →
    κ z < κ a → κ a < κ y → (1:ℝ)/2 < κ y-κ z → keepAt J i z ≤ keepAt J i y
  two : ∀ y z a b, cutoff J i.val < y → z=y+1 → a=z+1 → a ≤ cutoff J (i.val+1) →
    thresholdAt J i z = thresholdAt J i y + 2 → thresholdAt J i a = thresholdAt J i z + 3 →
    κ z < κ a → κ a < κ y → (1:ℝ)/2 < κ y-κ z →
    0 < b → b ≤ y-cutoff J i.val → mirrorTrigger (thresholdAt J i) κ y a b →
    ConfigTwoCertificate J i y z

/-- The ordinary alternative or the previous boundary tail. The degree
equation keeps δ signed in effect: an impossible negative cofactor has
no natural-number witness. -/
def WitnessRow (J : Set (Mono (n+1))) (i : Fin (n+1)) (κ : ℕ → ℝ)
    (a : ℕ) (M : Mono (n+1)) : Prop :=
  thresholdAt J i a ≤ M i ∨
    (M i + 1 = thresholdAt J i a ∧ cutoff J i.val + 2 ≤ cutoff J (i.val+1) ∧ ∃ z δ, cutoff J i.val ≤ z ∧ z < a ∧
      δ ≤ 1 ∧ mirrorIndex J i z + δ = mirrorIndex J i a + 3 ∧ κ z < κ a ∧
      dle (restrictTo i.val M) (unrankPrefix (n+1) i.val (mirrorIndex J i z)
        (keepAt J i z-1) + firstPower n δ))

private theorem threshold_mirror (J : Set (Mono (n+1))) (i : Fin (n+1)) (a : ℕ) :
    thresholdAt J i a + mirrorIndex J i a = a := by
  have h : mirrorIndex J i a ≤ a := Nat.find_min' _ le_rfl
  exact Nat.sub_add_cancel h

private theorem rise_on_row (hJ : SquareStaircase J) {i : Fin (n+1)} (hi : i.val+1 < n+1)
    {u v : ℕ} (hu : cutoff J i.val < u) (uv : u ≤ v) (hv : v ≤ cutoff J (i.val+1)) :
    thresholdAt J i u + 2*(v-u) ≤ thresholdAt J i v :=
  threshold_rise hJ i hu uv ((prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ _).2 hv)

private theorem exclude_trigger (hJ : SquareStaircase J) {i : Fin (n+1)} (hi : i.val+1 < n+1)
    {κ : ℕ → ℝ} (R : MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) κ)
    (L : ExceptionalRanks J i κ) {q g : Mono (n+1)} (hg : Minimal J g)
    (gl : inLevel (i.val+1) g) (hp : 0 < g i) (hit : g i = thresholdAt J i g.deg)
    {a b : ℕ} (src : prefixDegree (g+q) (i.val+1) = a+2) (ya : g.deg < a)
    (cap : a ≤ cutoff J (i.val+1)) (hb : 0 < b) (hby : b ≤ g.deg-cutoff J i.val)
    (old : WitnessRow J i κ a (g+q)) (loss : (g+q) i + 1 = thresholdAt J i a)
    (trig : mirrorTrigger (thresholdAt J i) κ g.deg a b) : False := by
  rcases old with ok | ⟨_,_,z,δ,hz,za,_,wdeg,err,upper⟩
  · omega
  have hy := head_offset hJ hg hp
  have span : cutoff J i.val+2 ≤ cutoff J (i.val+1) := by omega
  have deep := (t10_prefix_indices hJ hi span).1
  have pA := threshold_mirror J i a
  have pZ := threshold_mirror J i z
  have pY := threshold_mirror J i g.deg
  have lower := prefix_at_successor (g+q) i
  rw [src, prefix_add, boundary_prefix_degree gl hit] at lower
  obtain ⟨ay,gap,one | two⟩ := R.trigger_orders hy hz ya za cap hb hby err trig
    (fun _ _ => rise_on_row hJ hi) (by omega : thresholdAt J i a + δ + z = _)
    (by omega)
  · obtain ⟨yz,aa,dy,da,rfl⟩ := one
    have cmp := L.one z g.deg a hz yz aa cap dy da err ay gap
    have pos := (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ z).2 (by change z ≤ cutoff J (i.val+1); omega)
    have kp := keep_pos (i := i) pos
    obtain ⟨w,⟨wm,wr⟩,_⟩ := unique_boundary_witness hJ i z pos
    obtain ⟨wd,ws,wl⟩ := mem_prefixSlice.mp wm
    have room := rank_lt_card wl ws
    rw [rank_eq_potential hJ i.isLt.le _ wl ws,wd,wr] at room
    obtain ⟨vm,vr⟩ := unrankPrefix_spec hJ i.isLt room
    obtain ⟨vd,vs,vl⟩ := mem_prefixSlice.mp vm
    have zero : firstPower n 0 = 0 := by funext k; simp [firstPower]
    rw [zero, add_zero, restrict_add] at upper
    have gs : restrictTo i.val g ∉ J := by
      intro bad
      have le : restrictTo i.val g ≤ g := by
        intro k; by_cases h : k.val < i.val <;> simp [restrictTo,h]
      have eq := congrFun (hg.2 _ bad le) i
      simp [restrictTo] at eq
      omega
    let l : Fin (n+1) := ⟨i.val-1,by omega⟩
    have adj : l.val+1=i.val := by dsimp [l]; omega
    have rank := divisor_rank_le hJ (k := l) gs vs (adj ▸ restrict_level i.val g)
      (adj ▸ restrict_level i.val q) (adj ▸ vl)
      (by rw [vd, restrict_degree, restrict_degree, boundary_prefix_degree gl hit]; omega) upper
    have gr := generator_boundary_rank hJ gl hg hp hit
    have same : potential J (restrictTo i.val g) i.val = potential J g i.val :=
      potential_congr J (fun _ h => restrict_prefix h.le g)
    rw [adj,same,vr] at rank
    omega
  · obtain ⟨zy,aa,dz,da,rfl⟩ := two
    have cert := L.two g.deg z a b hy zy aa cap dz da err ay gap hb hby trig
    have eq : mirrorIndex J i g.deg = mirrorIndex J i z + 1 := by omega
    have empty : restrictTo i.val q = 0 := by
      have qd : (restrictTo i.val q).deg = 0 := by rw [restrict_degree]; omega
      funext k
      have le : restrictTo i.val q k ≤ (restrictTo i.val q).deg :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)
      exact Nat.eq_zero_of_le_zero (qd ▸ le)
    rw [restrict_add,empty,add_zero] at upper
    rcases cert with ⟨r,hr,rc,hl,hu,block⟩ | direct
    · exact boundary_generator_excluded_of_rank_ratios hJ hi span hg gl hp hit
        (za.le.trans cap) eq hr rc hl hu block upper
    · simp only [checkBoundaryPair,hilbertBoundary_correct hJ i hi _ (ya.le.trans cap),
        hilbertBoundary_correct hJ i hi _ (za.le.trans cap),ite_self,add_zero] at direct
      have cmp := prefixGrevlexLT_sound (j := i.val) (v := unrankPrefix _ _ _ _) (by
        intro l hl
        have ne : l ≠ 0 := by intro h; subst l; change i.val ≤ 0 at hl; omega
        simp [unrankPrefix_level _ _ _ _ l hl,firstPower,ne])
        (unrankPrefix_level _ _ _ _) direct
      rcases dle_trans (boundary_generator_lower hJ hg gl hp hit) upper with lt | same
      · exact dlt_asymm cmp lt
      · exact dlt_irrefl _ (same ▸ cmp)


private theorem WitnessRow.bound {i : Fin (n+1)} {κ : ℕ → ℝ} {a : ℕ} {M : Mono (n+1)}
    (h : WitnessRow J i κ a M) : thresholdAt J i a ≤ M i + 1 := by
  rcases h with h | ⟨h,_⟩ <;> omega

/-- Step 2.5 at a positive target offset, when the head ends at i and
loses b factors from its prefix. -/
theorem witnessRow_drop_of_standard (hJ : SquareStaircase J) {i : Fin (n+1)} (hi : i.val+1 < n+1)
    {κ : ℕ → ℝ} (R : MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) κ)
    (L : ExceptionalRanks J i κ) {q g t : Mono (n+1)} (hg : Minimal J g)
    (gl : inLevel (i.val+1) g) (hp : 0 < g i) (st : restrictTo (i.val+1) t ∉ J) {a b : ℕ}
    (src : prefixDegree (g+q) (i.val+1) = a+2)
    (cap : a ≤ cutoff J (i.val+1)) (ya : g.deg < a) (hb : 0 < b)
    (drop : prefixDegree t (i.val+1) + b = g.deg) (dst : cutoff J i.val < a-b)
    (old : WitnessRow J i κ a (g+q)) : WitnessRow J i κ (a-b) (t+q) := by
  let D := cutoff J i.val
  let y := g.deg
  let T := thresholdAt J i
  have hy : D < y := head_offset hJ hg hp
  have gen : g i ≤ T y := generator_below_threshold hJ hg gl hp
  have start : T a ≤ g i + q i + 1 := old.bound
  have ya' : y < a := ya
  by_cases past : y-D < b
  · have loss := (R.defect hy ya cap (by omega : 0 < y-D) le_rfl).1
    have rise := rise_on_row hJ hi dst (by omega : a-b ≤ a-(y-D)) (by omega : a-(y-D) ≤ _)
    have atD : y-(y-D)=D := by omega
    rw [chordDefect,atD,threshold_zero_before hJ i (a := D) le_rfl] at loss
    change ((T y:ℤ)-0)-((T a:ℤ)-T (a-(y-D))) ≤ 1 at loss
    change T (a-b) + 2*(a-(y-D)-(a-b)) ≤ T (a-(y-D)) at rise
    left; change T (a-b) ≤ t i+q i; omega
  have by' : b ≤ y-D := by omega
  have tdeg : prefixDegree t (i.val+1) = y-b := by omega
  have tail : T (y-b) ≤ t i := threshold_of_standard_prefix hJ i st tdeg.ge
  let η : ℤ := (T a : ℤ) - (g i+q i : ℕ)
  let η' : ℤ := (T (a-b) : ℤ) - (t i+q i : ℕ)
  let εg : ℤ := (T y : ℤ) - g i
  let εt : ℤ := (t i : ℤ) - T (y-b)
  let Δ := chordDefect T y a b
  have update : η' = η + Δ - εg - εt := by
    dsimp only [η',η,Δ,chordDefect,εg,εt]; omega
  have eta : η ≤ 1 := by dsimp [η]; omega
  have eg : 0 ≤ εg := by dsimp [εg]; omega
  have et : 0 ≤ εt := by dsimp [εt]; omega
  have chord := R.defect hy ya cap hb by'
  have blocked (one : η=1) (hit : εg=0) (trigger : mirrorTrigger T κ y a b) : False := by
    apply exclude_trigger hJ hi R L hg gl hp (a := a) (b := b) _ src ya cap hb by' old _ trigger
    · change g i = T y; dsimp only [εg] at hit; omega
    · change g i+q i+1 = T a; dsimp only [η] at one; omega
  by_cases ordinary : η' ≤ 0
  · left; change T (a-b) ≤ t i+q i; dsimp only [η'] at ordinary; omega
  have tri := defect_cases eta chord.1 eg et
    (fun ⟨one,delta,hit⟩ => blocked one hit (Or.inl delta)) (by omega : 0 < η+Δ-εg-εt)
  obtain ⟨tHit,total,cases⟩ := tri
  have err : κ (y-b) < κ (a-b) := by
    rcases cases with ⟨_,one,_⟩ | ⟨_,one,_⟩ | ⟨one,zero,hit⟩
    · exact (chord.2.1 one).2
    · exact (chord.2.1 one).2
    · by_contra! bad
      exact blocked one hit (Or.inr ⟨zero,bad⟩)
  have heavy := R.heavy (by omega : D ≤ y-b) (by omega : y-b < a-b) (by omega) err
  have eq : t i = thresholdAt J i (prefixDegree t (i.val+1)) := by
    rw [tdeg]; change t i = T (y-b); dsimp only [εt] at tHit; omega
  have upper := boundary_witness_of_standard_prefix hJ i st q eq
  dsimp only at upper
  rw [tdeg] at upper
  have add := prefix_add g q (i.val+1)
  rw [src,prefix_full gl] at add
  have add' := prefix_add t q (i.val+1)
  have lower := prefix_at_successor (t+q) i
  rw [prefix_add t q i.val] at lower
  have pt := prefix_at_successor t i
  have pm := threshold_mirror J i (y-b)
  have pm' := threshold_mirror J i (a-b)
  have loss : t i+q i+1 = T (a-b) := by
    have one : η' = 1 := update.trans (by rw [total,tHit,sub_zero])
    dsimp only [η'] at one
    omega
  rw [tdeg] at eq pt
  change t i = T (y-b) at eq
  change T (y-b) + _ = _ at pm
  change T (a-b) + _ = _ at pm'
  change T (y-b) + _ + 1 ≤ T (a-b) at heavy
  change prefixDegree (t+q) _ = prefixDegree t _ + prefixDegree q _ + (t i+q i) at lower
  change a+2=y+_ at add
  right
  exact ⟨loss, by dsimp only [D] at hy; omega, y-b, prefixDegree q i.val,
    by omega, by omega, by omega, by omega, err, upper⟩

/-- The last-variable power and the counting envelope accompany the row
alternatives. On short rows no analytic premise is required. -/
def WitnessEnvelope (J : Set (Mono (n+1))) (κ : Fin (n+1) → ℕ → ℝ)
    (d : ℕ) (M : Mono (n+1)) : Prop :=
  M.deg = d ∧ 2*(d-2)-(n+1) ≤ M (Fin.last n) ∧ Envelope (cutoff J) 2 M ∧
    ∀ i : Fin (n+1), i.val+1 < n+1 → WitnessRow J i (κ i) (prefixDegree M (i.val+1)-2) M

theorem witnessEnvelope_seed (hJ : SquareStaircase J) {κ : Fin (n+1) → ℕ → ℝ}
    {d : ℕ} (hd : 3 ≤ d) {M : Mono (n+1)} (hs : Seed J d M) : WitnessEnvelope J κ d M :=
  ⟨reach_degree (.seed hs), reach_last_power hJ (.seed hs), seed_in_envelope hJ hd hs,
    fun i _ => Or.inl (seed_threshold hJ hd hs i)⟩

/-- Outside the head prefix the shared cofactor has at most two factors.
This includes unit cofactors at reducible columns of lower degree. -/
theorem WitnessEnvelope.cofactor (hJ : SquareStaircase J) {κ : Fin (n+1) → ℕ → ℝ}
    {d : ℕ} {g q : Mono (n+1)} (src : WitnessEnvelope J κ d (g+q))
    (hg : Minimal J g) {j : ℕ} (outside : ¬ inLevel j g) : prefixDegree q j ≤ 2 := by
  obtain ⟨deg,power,env,old⟩ := src
  by_cases high : g.deg < d
  · apply cofactor_of_bounded_last hJ deg power env hg high _ outside
    intro i hi gl hp _ hard
    have hy := head_offset hJ hg hp
    have cap := env (i.val+1) hi
    exact compress_from_threshold hJ hg gl hp hard
      (rise_on_row hJ hi hy (by omega) (by omega)) (old i hi).bound
  · have sum : g.deg + q.deg = d := by simpa [Mono.deg, Finset.sum_add_distrib] using deg
    exact (Nat.sub_le q.deg _).trans (by omega)

/-- Theorem 6 for any single shared cofactor, even when no derivation of
the source was supplied. L1 and L2 are used only on long proper rows. -/
theorem witnessEnvelope_replace (hJ : SquareStaircase J) {κ : Fin (n+1) → ℕ → ℝ}
    (rows : ∀ i : Fin (n+1), i.val+1 < n+1 → cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) (κ i) ∧
      ExceptionalRanks J i (κ i))
    {d : ℕ} {q g t : Mono (n+1)} (src : WitnessEnvelope J κ d (g+q))
    (hg : Minimal J g) (ht : Tail J g t) : WitnessEnvelope J κ d (t+q) := by
  by_cases eq : t=g
  · simpa [eq] using src
  have comp (j : ℕ) (outside : ¬ inLevel j g) : prefixDegree q j ≤ 2 :=
    src.cofactor hJ hg outside
  obtain ⟨deg,power,env,old⟩ := src
  obtain ⟨dt,ord,_⟩ := ht.resolve_left eq
  have newEnv := compressed_step hJ env ht (fun j _ => comp j)
  have dsum (v : Mono (n+1)) : (v+q).deg = v.deg+q.deg := by simp [Mono.deg,sum_add_distrib]
  refine ⟨by rw [dsum,dt,← dsum,deg], power.trans (Nat.add_le_add_right
    (last_exponent_le (k := Fin.last n) (inLevel_top t) (inLevel_top g) dt ord) _),
    newEnv, fun i hi => ?_⟩
  let j := i.val+1
  let a := prefixDegree (g+q) j-2
  let x := prefixDegree (t+q) j-2
  change WitnessRow J i (κ i) x (t+q)
  have start : WitnessRow J i (κ i) a (g+q) := old i hi
  have cap : a ≤ cutoff J j := by have := env j hi; dsimp [a]; omega
  by_cases gl : inLevel j g
  · have add := prefix_add g q j
    rw [prefix_full gl] at add
    have add' := prefix_add t q j
    by_cases tl : inLevel j t
    · rw [prefix_full tl,dt] at add'
      have same : x=a := by dsimp [x,a]; omega
      rw [same]
      have exp := last_exponent_le (k := i) tl gl dt ord
      by_cases tie : t i=g i
      · rcases start with ok | ⟨loss,span,z,δ,hz,za,hδ,wd,err,upper⟩
        · left; simpa only [Pi.add_apply,tie] using ok
        · right
          exact ⟨by simpa only [Pi.add_apply,tie] using loss,span,z,δ,hz,za,hδ,wd,err,
            preserve_prefix_witness gl tl ht tie upper⟩
      · left
        have bound := start.bound
        change _ ≤ g i+q i+1 at bound
        change _ ≤ t i+q i; omega
    have less := prefix_lt_of_outside tl
    have st := standard_of_tail_outside hJ tl ht eq
    by_cases low : x ≤ cutoff J i.val
    · left; rw [threshold_zero_before hJ i low]; omega
    have xa : x < a := by dsimp only [x,a] at *; omega
    by_cases noHead : g i=0
    · have ex := start.bound
      change _ ≤ g i+q i+1 at ex
      have rise := rise_on_row hJ hi (by omega : cutoff J i.val < x) xa.le cap
      left; change _ ≤ t i+q i; omega
    by_cases small : prefixDegree q j ≤ 2
    · left
      exact (threshold_of_standard_prefix hJ i st (a := x) (by change x ≤ prefixDegree t j; dsimp [x]; omega)).trans
        (Nat.le_add_right _ _)
    have hp : 0 < g i := Nat.pos_of_ne_zero noHead
    have hy := head_offset hJ hg hp
    have ya : g.deg < a := by dsimp [a]; omega
    have span : cutoff J i.val+2 ≤ cutoff J (i.val+1) := by change _ ≤ cutoff J j; omega
    obtain ⟨R,L⟩ := rows i hi span
    let b := g.deg-prefixDegree t j
    have hb : 0 < b := by dsimp [b]; omega
    have hx : x=a-b := by dsimp only [x,a,b]; omega
    rw [hx]
    apply witnessRow_drop_of_standard hJ hi R L hg gl hp st (q := q) (by change prefixDegree (g+q) j = a+2; dsimp [a]; omega) cap ya hb
      (by change prefixDegree t j+b=g.deg; dsimp [b]; omega) (by omega) start
  · exact Or.inl (reset_threshold hJ i gl ht eq (comp j gl))

/-- Theorem 6 for any single shared cofactor, even when no derivation of
the source was supplied. L1 and L2 are used only on long proper rows. -/
theorem witnessEnvelope_step (hJ : SquareStaircase J) {κ : Fin (n+1) → ℕ → ℝ}
    (rows : ∀ i : Fin (n+1), i.val+1 < n+1 → cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) (κ i) ∧
      ExceptionalRanks J i (κ i))
    {d : ℕ} {q g t : Mono (n+1)} (src : WitnessEnvelope J κ d (g+q))
    (hg : Minimal J g) (_high : g.deg < d) (ht : Tail J g t) : WitnessEnvelope J κ d (t+q) :=
  witnessEnvelope_replace hJ rows src hg ht

theorem reach_witnessEnvelope (hJ : SquareStaircase J) {κ : Fin (n+1) → ℕ → ℝ}
    (rows : ∀ i : Fin (n+1), i.val+1 < n+1 → cutoff J i.val+2 ≤ cutoff J (i.val+1) →
      MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) (κ i) ∧
      ExceptionalRanks J i (κ i))
    {d : ℕ} (hd : 3 ≤ d) {M : Mono (n+1)} (hr : Reach J d M) : WitnessEnvelope J κ d M :=
  reach_least (fun _ => witnessEnvelope_seed hJ hd)
    (fun _ _ _ src hg _ high ht => witnessEnvelope_step hJ rows src hg high ht) hr

/-- The uniform strict width bound conditional on just the two row estimates. -/
theorem squareMQWidth_of_mirror_and_ranks
    (estimates : ∀ (n : ℕ) (J : Set (Mono (n+1))), 2 ≤ n+1 → SquareStaircase J →
      ∃ κ : Fin (n+1) → ℕ → ℝ, ∀ i : Fin (n+1), i.val+1 < n+1 →
        cutoff J i.val+2 ≤ cutoff J (i.val+1) →
        MirrorSamples (cutoff J i.val) (cutoff J (i.val+1)) (thresholdAt J i) (κ i) ∧
        ExceptionalRanks J i (κ i)) : SquareMQWidth := by
  apply squareMQWidth_of_inclusion
  intro n d J hn hJ hd _ M hr
  obtain ⟨_,rows⟩ := estimates n J hn hJ
  exact (reach_witnessEnvelope hJ rows hd hr).2.2.1

end F4Support.SquareMQ
