import F4Proofs.Closure.WitnessObstruction

namespace F4Support.SquareMQ
open Mono Finset

/-- Lexicographic lower bound on the exponents of two adjacent variables,
    with the last variable of the prefix compared first. -/
def ExpPairLE (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ (p.1 = q.1 → p.2 ≤ q.2)

instance (p q : ℕ × ℕ) : Decidable (ExpPairLE p q) := by unfold ExpPairLE; infer_instance

theorem ExpPairLE.trans {p q r} (h : ExpPairLE p q) (h' : ExpPairLE q r) : ExpPairLE p r := by
  unfold ExpPairLE at *
  omega

/-- The two boundary ranks share a mirror column. One bounds standard
    monomials from below in exponent order, the other bounds heads from above. -/
def boundaryExpPair (m k e : ℕ) (head : Bool) : ℕ × ℕ :=
  (e - (hilbertBoundary m k e).1, boundaryTop m k e head)

private theorem rank_index_mono (row : List ℕ) {r s : ℕ} (h : r ≤ s) :
    row.findIdx (fun v => r < v) ≤ row.findIdx (fun v => s < v) :=
  List.findIdx_le_findIdx (fun _ _ hv => decide_eq_true ((h.trans_lt (of_decide_eq_true hv))))

private theorem preceding_exponent {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i l : Fin m} (adj : l.val+1 = i.val) {v : Mono m} (std : restrictTo i.val v ∉ J) :
    v l = prefixDegree v i.val -
      (hilbertRow m (m-i.val)).findIdx (fun x => potential J v i.val < x) := by
  have idx := (hilbertRow_rank_block hJ std l.val (by omega)).1
  rw [adj, restrict_prefix (by omega : l.val ≤ i.val) v] at idx
  have same : potential J (restrictTo i.val v) i.val = potential J v i.val :=
    potential_congr J (fun _ h => restrict_prefix h.le v)
  rw [same] at idx
  rw [idx]
  have add := prefix_at_successor v l
  rw [adj] at add
  omega

theorem standard_exp_pair {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i l : Fin m} (adj : l.val+1 = i.val) (hi : i.val+1 < m) {v : Mono m}
    (level : inLevel (i.val+1) v) (std : v ∉ J) :
    ExpPairLE (boundaryExpPair m (m-(i.val+1)) v.deg false) (v i, v l) := by
  have cap := (prefix_nonempty_iff_le_cutoff hJ ⟨i.val+1,hi⟩ v.deg).1
    ⟨v, mem_prefixSlice.mpr ⟨rfl,std,level⟩⟩
  simp only [ExpPairLE, boundaryExpPair, boundaryTop, hilbertBoundary_correct hJ i hi _ cap,
    Bool.false_eq_true, if_false]
  refine ⟨standard_above_threshold hJ level std, fun eq => ?_⟩
  have rank := standard_boundary_rank hJ level std eq.symm
  have cmp := rank_index_mono (hilbertRow m (m-i.val)) (Nat.le_sub_one_of_lt rank)
  rw [preceding_exponent hJ adj (standard_restrict hJ std _), boundary_prefix_degree level eq.symm,
    show m-(i.val+1)+1 = m-i.val by omega]
  exact Nat.sub_le_sub_left cmp _

theorem generator_exp_pair {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i l : Fin m} (adj : l.val+1 = i.val) (hi : i.val+1 < m) {g : Mono m}
    (level : inLevel (i.val+1) g) (hg : Minimal J g) (hp : 0 < g i)
    (cap : g.deg ≤ cutoff J (i.val+1)) :
    ExpPairLE (g i, g l) (boundaryExpPair m (m-(i.val+1)) g.deg true) := by
  simp only [ExpPairLE, boundaryExpPair, boundaryTop, hilbertBoundary_correct hJ i hi _ cap, if_true]
  refine ⟨generator_below_threshold hJ hg level hp, fun eq => ?_⟩
  have std : restrictTo i.val g ∉ J := by
    intro bad
    have le : restrictTo i.val g ≤ g := by
      intro u; by_cases h : u.val < i.val <;> simp [restrictTo,h]
    have e := congrFun (hg.2 _ bad le) i
    simp [restrictTo] at e
    omega
  have cmp := rank_index_mono (hilbertRow m (m-i.val)) (generator_boundary_rank hJ level hg hp eq)
  rw [preceding_exponent hJ adj std, boundary_prefix_degree level eq,
    show m-(i.val+1)+1 = m-i.val by omega]
  exact Nat.sub_le_sub_left cmp _

/-- At a fixed prefix degree grevlex descent can only increase the pair of
    exponents in lexicographic order. -/
theorem pair_of_descent {m : ℕ} {i l : Fin m} (adj : l.val+1 = i.val)
    {t g : Mono m} (tl : inLevel (i.val+1) t) (gl : inLevel (i.val+1) g)
    (deg : t.deg = g.deg) (ord : dlt t g) : ExpPairLE (g i,g l) (t i,t l) := by
  refine ⟨last_exponent_le tl gl deg ord, fun same => ?_⟩
  obtain ⟨k, diff, after⟩ := (dlt_iff_exists_exp deg).mp ord
  by_cases lt : k < l
  · exact (after l lt).ge
  by_cases eq : k = l
  · subst k; omega
  by_cases eq : k = i
  · subst k; omega
  have above : i.val+1 ≤ k.val := by
    have ne₁ : k.val ≠ l.val := fun e => ‹k ≠ l› (Fin.ext e)
    have ne₂ : k.val ≠ i.val := fun e => eq (Fin.ext e)
    omega
  rw [tl k above, gl k above] at diff
  omega

/-- At offset zero the certificate retains no exponent information. -/
def offsetExpPair (m k D w : ℕ) (head : Bool) : ℕ × ℕ :=
  if w = 0 then (0,0) else boundaryExpPair m k (D+w) head

/-- Local rules for a proposed table. For a head at y<a the full prefix
    degree of the cofactor is c=a-y+2. If u is its last exponent, c-u
    bounds its preceding exponent. A drop of b may pass below the peak. -/
structure ExponentPairRow (s : ℕ) (S G B : ℕ → ℕ × ℕ) : Prop where
  zero : B 0 = (0,0)
  seed : ∀ a ≤ s, ExpPairLE (B a) (S a)
  drop : ∀ x a, x < a → a ≤ s → ExpPairLE (B x) ((B a).1,0)
  feasible : ∀ y a u, 0 < y → y < a → a ≤ s → u ≤ a-y+2 →
    ExpPairLE (B a) ((G y).1+u, (G y).2+(a-y+2-u)) →
    a-y+2-u ≤ 2 ∧ ∀ b, 0 < b → b < a →
      ExpPairLE (B (a-b)) ((S (y-b)).1+u, (S (y-b)).2)

private theorem standard_divisor_pair {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i l : Fin m} (adj : l.val+1 = i.val) (hi : i.val+1 < m) {v : Mono m}
    (st : restrictTo (i.val+1) v ∉ J) {w : ℕ} (hw : w ≤ prefixDegree v (i.val+1)-cutoff J i.val) :
    ExpPairLE (offsetExpPair m (m-(i.val+1)) (cutoff J i.val) w false) (v i,v l) := by
  by_cases zero : w = 0
  · simp [offsetExpPair, zero, ExpPairLE]
  let s := restrictTo (i.val+1) v
  let e := cutoff J i.val+w
  let t := s.trunc e
  have le : t ≤ s := trunc_le _ _
  have deg : t.deg = e := by simp [t,s,restrict_degree, min_eq_right (show e ≤ prefixDegree v (i.val+1) by dsimp [e]; omega)]
  have level : inLevel (i.val+1) t := fun a ha => Nat.eq_zero_of_le_zero ((restrict_level _ v a ha) ▸ le a)
  have lb := standard_exp_pair hJ adj hi level (fun bad => st (hJ.1 t bad s le))
  rw [deg] at lb
  rw [offsetExpPair, if_neg zero]
  apply lb.trans
  exact ⟨by simpa [s,restrictTo] using le i, fun _ => by
    simpa [s,restrictTo,show l.val < i.val+1 by omega] using le l⟩

private theorem seed_exp_pair {m d : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i l : Fin m} (adj : l.val+1 = i.val) (hi : i.val+1 < m) {M : Mono m}
    (hd : 3 ≤ d) (seed : Seed J d M) :
    ExpPairLE (offsetExpPair m (m-(i.val+1)) (cutoff J i.val)
      (prefixDegree M (i.val+1)-2-cutoff J i.val) false) (M i,M l) := by
  rcases seed with h | ⟨g,hg,gd,k,_,_,_,rfl⟩
  · omega
  let s := g.trunc (g.deg-1)
  let x : Mono m := fun a => if a=k then 1 else 0
  have le : s ≤ g := trunc_le _ _
  have sd : s.deg = g.deg-1 := by simp [s]
  have st : s ∉ J := by intro bad; rw [hg.2 _ bad le] at sd; omega
  have xd : x.deg = 1 := by simp [x,Mono.deg]
  have xt : prefixDegree x (i.val+1) ≤ 1 := by unfold prefixDegree; omega
  change ExpPairLE (offsetExpPair _ _ _ (prefixDegree (g+x) _-2-_) false) (g i+x i,g l+x l)
  apply (standard_divisor_pair hJ adj hi (standard_restrict hJ st _) ?_).trans
  · exact ⟨(le i).trans (Nat.le_add_right _ _), fun _ => (le l).trans (Nat.le_add_right _ _)⟩
  · rw [prefix_add]; dsimp only [s]; rw [prefix_trunc]; omega

/-- The numerical feasibility test is forced by divisibility. It bounds
    the lower cofactor and supplies every positive-offset drop of this head. -/
private theorem feasible_head {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i l : Fin m} (adj : l.val+1 = i.val) (hi : i.val+1 < m) {g q : Mono m}
    (hg : Minimal J g) (gl : inLevel (i.val+1) g) (hp : 0 < g i)
    {B : ℕ → ℕ × ℕ} {s : ℕ} (fits : s ≤ cutoff J (i.val+1)-cutoff J i.val)
    (R : ExponentPairRow s
      (fun w => offsetExpPair m (m-(i.val+1)) (cutoff J i.val) w false)
      (fun w => offsetExpPair m (m-(i.val+1)) (cutoff J i.val) w true) B)
    {a : ℕ} (src : prefixDegree (g+q) (i.val+1) = cutoff J i.val+a+2)
    (cap : a ≤ s) (hard : g.deg-cutoff J i.val < a)
    (old : ExpPairLE (B a) (g i+q i,g l+q l)) :
    prefixDegree q i.val ≤ 2 ∧ ∀ b, 0 < b → b < a →
      let S := offsetExpPair m (m-(i.val+1)) (cutoff J i.val) (g.deg-cutoff J i.val-b) false
      ExpPairLE (B (a-b)) (S.1+q i,S.2) := by
  let D := cutoff J i.val
  let y := g.deg-D
  have dy := head_offset hJ hg hp
  have add := prefix_add g q (i.val+1)
  rw [prefix_full gl] at add
  have qe := prefix_at_successor q i
  have ql := prefix_at_successor q l
  rw [adj] at ql
  have total : prefixDegree q (i.val+1) = a-y+2 := by dsimp [y,D]; omega
  have upper := generator_exp_pair hJ adj hi gl hg hp (by omega)
  have head : offsetExpPair m (m-(i.val+1)) D y true = boundaryExpPair m (m-(i.val+1)) g.deg true := by
    simp [y,D,offsetExpPair,show g.deg-cutoff J i.val ≠ 0 by omega,Nat.add_sub_of_le dy.le]
  have ok := R.feasible y a (q i) (by dsimp [y,D]; omega) hard cap (by omega) (by
    rw [head]
    unfold ExpPairLE at upper old ⊢
    dsimp only at *
    omega)
  exact ⟨by have := ok.1; omega, ok.2⟩

/-- Rows need only extend to the offsets attained at the given degree.
    The envelope is available at the start of each inductive step. -/
theorem reach_envelope_of_capped_exp_pairs {n d : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (hd : 3 ≤ d) (s : Fin (n+1) → ℕ)
    (fits : ∀ i : Fin (n+1), i.val+1 < n+1 → s i ≤ cutoff J (i.val+1)-cutoff J i.val)
    (covers : ∀ {M}, Reach J d M → Envelope (cutoff J) 2 M →
      ∀ i : Fin (n+1), i.val+1 < n+1 → prefixDegree M (i.val+1)-2-cutoff J i.val ≤ s i)
    (B : Fin (n+1) → ℕ → ℕ × ℕ)
    (rows : ∀ i : Fin (n+1), 0 < i.val → i.val+1 < n+1 →
      ExponentPairRow (s i)
        (fun w => offsetExpPair (n+1) (n+1-(i.val+1)) (cutoff J i.val) w false)
        (fun w => offsetExpPair (n+1) (n+1-(i.val+1)) (cutoff J i.val) w true) (B i))
    {M} (hr : Reach J d M) : Envelope (cutoff J) 2 M := by
  let offset (v : Mono (n+1)) (i : Fin (n+1)) := prefixDegree v (i.val+1)-2-cutoff J i.val
  suffices Envelope (cutoff J) 2 M ∧ ∀ i l : Fin (n+1), l.val+1 = i.val → i.val+1 < n+1 →
      ExpPairLE (B i (offset M i)) (M i,M l) from this.1
  induction hr with
  | seed hs =>
    have env := seed_in_envelope hJ hd hs
    refine ⟨env, fun i l adj hi => ?_⟩
    exact ((rows i (by omega) hi).seed _ (covers (.seed hs) env i hi)).trans (seed_exp_pair hJ adj hi hd hs)
  | @step q g t hr hg low high tail ih =>
    obtain ⟨env,old⟩ := ih
    have comp (j : ℕ) (out : ¬ inLevel j g) : prefixDegree q j ≤ 2 := by
      apply cofactor_of_interior_step hJ hr env hg high _ out
      intro i hi gl hp _ hard
      by_cases zero : i.val = 0
      · simp [zero,prefixDegree]
      let l : Fin (n+1) := ⟨i.val-1,by omega⟩
      have adj : l.val+1 = i.val := by dsimp [l]; omega
      have dy := head_offset hJ hg hp
      exact (feasible_head hJ adj hi hg gl hp (fits i hi) (rows i (by omega) hi)
        (a := offset (g+q) i) (by dsimp [offset]; omega) (covers hr env i hi)
        (by dsimp [offset]; omega) (old i l adj hi)).1
    have newEnv := compressed_step hJ env tail (fun j _ => comp j)
    refine ⟨newEnv,fun i l adj hi => ?_⟩
    let j := i.val+1
    let D := cutoff J i.val
    let a := offset (g+q) i
    let x := offset (t+q) i
    have R := rows i (by omega) hi
    have cap : a ≤ s i := covers hr env i hi
    have cap' : x ≤ s i := covers (.step hr hg low high tail) newEnv i hi
    have start : ExpPairLE (B i a) (g i+q i,g l+q l) := old i l adj hi
    change ExpPairLE (B i x) (t i+q i,t l+q l)
    by_cases zero : x = 0
    · simp [zero,R.zero,ExpPairLE]
    by_cases eq : t = g
    · subst t; exact start
    have ⟨deg,ord,_⟩ := tail.resolve_left eq
    have add := prefix_add g q j
    have add' := prefix_add t q j
    have reset (st : restrictTo j t ∉ J) (small : prefixDegree q j ≤ 2) :
        ExpPairLE (B i x) (t i+q i,t l+q l) := by
      apply (R.seed x cap').trans
      apply (standard_divisor_pair hJ adj hi st (show x ≤ prefixDegree t j-D by
        dsimp [x,offset,D,j] at *; omega)).trans
      exact ⟨Nat.le_add_right _ _,fun _ => Nat.le_add_right _ _⟩
    by_cases gl : inLevel j g
    · rw [prefix_full gl] at add
      by_cases tl : inLevel j t
      · rw [prefix_full tl,deg] at add'
        have same : x = a := by dsimp [x,a,offset]; dsimp [j] at *; omega
        rw [same]
        apply start.trans
        have cmp := pair_of_descent adj tl gl deg ord
        unfold ExpPairLE at cmp ⊢
        dsimp only at *
        omega
      have st := standard_of_tail_outside hJ tl tail eq
      by_cases small : prefixDegree q j ≤ 2
      · exact reset st small
      have lt := prefix_lt_of_outside tl
      let b := g.deg-prefixDegree t j
      have bx : 0 < b := by dsimp [b]; omega
      have dest : x+b = a := by dsimp [x,a,offset,b,j] at *; omega
      by_cases hp : g i = 0
      · apply (R.drop x a (by omega) cap).trans
        have h := start.1
        exact ⟨by omega,fun _ => Nat.zero_le _⟩
      have dy := head_offset hJ hg (Nat.pos_of_ne_zero hp)
      have src : prefixDegree (g+q) j = D+a+2 := by dsimp [D,a,offset,j] at *; omega
      have feasible := feasible_head hJ adj hi hg gl (Nat.pos_of_ne_zero hp) (fits i hi) R src cap
        (by dsimp [D] at *; omega) start
      have move := feasible.2 b bx (by omega)
      rw [show a-b = x by omega] at move
      apply move.trans
      have lower := standard_divisor_pair hJ adj hi st
        (w := g.deg-D-b) (by change _ ≤ prefixDegree t j-D; dsimp [b]; omega)
      unfold ExpPairLE at lower ⊢
      dsimp only [D] at lower ⊢
      omega
    · exact reset (tail_prefix_standard hJ gl tail eq) (comp j gl)

/-- Induction over all actual reducer transitions using the two adjacent
    exponents at each proper prefix. The one-variable prefix has empty
    lower cofactor and needs no numerical certificate. -/
theorem reach_envelope_of_exp_pairs {n d : ℕ} {J : Set (Mono (n+1))}
    (hJ : SquareStaircase J) (hd : 3 ≤ d) (B : Fin (n+1) → ℕ → ℕ × ℕ)
    (rows : ∀ i : Fin (n+1), 0 < i.val → i.val+1 < n+1 →
      ExponentPairRow (cutoff J (i.val+1)-cutoff J i.val)
        (fun w => offsetExpPair (n+1) (n+1-(i.val+1)) (cutoff J i.val) w false)
        (fun w => offsetExpPair (n+1) (n+1-(i.val+1)) (cutoff J i.val) w true) (B i))
    {M} (hr : Reach J d M) : Envelope (cutoff J) 2 M := by
  apply reach_envelope_of_capped_exp_pairs hJ hd
    (fun i => cutoff J (i.val+1)-cutoff J i.val) (fun _ _ => le_rfl) _ B rows hr
  intro v _ env i hi
  have := env (i.val+1) hi
  omega

end F4Support.SquareMQ
