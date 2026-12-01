import F4Proofs.Affine.SquareReplayCompletion
import F4Proofs.Affine.SquareReplayProfile
import F4Proofs.Affine.SparsePrefixGeometry
import F4Proofs.Algorithm.Rows

namespace F4Support.AffineReturns.SquareReplay

open DegreeCompletion SquareMQ Pairs Mono Finset MvPolynomial
open scoped Classical

variable {r d : ℕ} {K : Type*} [Field K] {m : MonomialOrder (Fin r)}

def Earlier (u v : Mono r) : Prop := u.deg < v.deg ∨ (u.deg = v.deg ∧ dlt v u)

private theorem earlier_ne {u v : Mono r} (h : Earlier u v) : u ≠ v := by
  rintro rfl
  exact h.elim (Nat.lt_irrefl _) (fun h => dlt_irrefl _ h.2)

/-- The two deletion tests and insertion tie-break as invariants of the live queue. -/
structure QueueFacts (heads : List (Mono r)) (Q : Finset (Edge r)) : Prop where
  order : ∀ p ∈ Q, Earlier p.1 p.2
  right_mem : ∀ p ∈ Q, p.2 ∈ heads
  chain : ∀ p ∈ Q, ∀ w ∈ heads, w ≤ mlcm p.1 p.2 →
    mlcm p.1 w = mlcm p.1 p.2 ∨ mlcm p.2 w = mlcm p.1 p.2
  unique : ∀ p ∈ Q, ∀ q ∈ Q, p.2 = q.2 → mlcm p.1 p.2 = mlcm q.1 q.2 → p = q

  first : ∀ p ∈ Q, ∃ a : Fin heads.length, heads.get a = p.1 ∧
    ∀ j < a, ¬ heads.get j ≤ mlcm p.1 p.2

private theorem QueueFacts.subset {L : List (Mono r)} {Q P : Finset (Edge r)}
    (facts : QueueFacts L Q) (sub : P ⊆ Q) : QueueFacts L P :=
  ⟨fun p hp => facts.order p (sub hp), fun p hp => facts.right_mem p (sub hp),
   fun p hp => facts.chain p (sub hp), fun p hp q hq => facts.unique p (sub hp) q (sub hq), fun p hp => facts.first p (sub hp)⟩

private theorem QueueFacts.insert {L : List (Mono r)} {Q : Finset (Edge r)}
    (facts : QueueFacts L Q) (v : Mono r) (before : ∀ w ∈ L, Earlier w v) :
    QueueFacts (L ++ [v]) (insertQueue L.get v Q) := by
  classical
  let new := fun (p : Edge r) => ∃ i, retained L.get v i ∧ p = (L.get i,v)
  have split (p) (hp : p ∈ insertQueue L.get v Q) : (p ∈ Q ∧ survivesInsertion p v) ∨ new p := by
    rcases mem_union.mp hp with old | added
    · exact Or.inl (mem_filter.mp old)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp added
      exact Or.inr ⟨i,(mem_filter.mp hi).2,rfl⟩
  have fresh (p) (hp : p ∈ Q) : p.2 ≠ v := earlier_ne (before _ (facts.right_mem p hp))
  constructor
  · intro p hp
    rcases split p hp with old | ⟨i,_,rfl⟩
    · exact facts.order p old.1
    · exact before _ (List.get_mem ..)
  · intro p hp
    rcases split p hp with old | ⟨i,_,rfl⟩
    · exact List.mem_append_left _ (facts.right_mem p old.1)
    · simp
  · intro p hp w hw dvd
    rcases split p hp with old | ⟨i,ret,rfl⟩
    · rcases List.mem_append.mp hw with prev | added
      · exact facts.chain _ old.1 w prev dvd
      · obtain rfl : w = v := List.mem_singleton.mp added
        exact Classical.byContradiction fun ne => old.2
          ⟨lt_of_le_of_ne (mlcm_le (le_mlcm_left p.1 p.2) dvd) (fun h => ne (.inl h)),
           lt_of_le_of_ne (mlcm_le (le_mlcm_right p.1 p.2) dvd) (fun h => ne (.inr h))⟩
    · rcases List.mem_append.mp hw with prev | added
      · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp prev
        right
        rw [mlcm_comm v]
        exact (mlcm_le dvd (le_mlcm_right (L.get i) v)).eq_of_not_lt (fun lt => ret.1 ⟨j,lt⟩)
      · obtain rfl : w = v := List.mem_singleton.mp added
        exact Or.inl rfl
  · intro p hp q hq same eq
    rcases split p hp with old | ⟨i,ri,rfl⟩ <;> rcases split q hq with prev | ⟨j,rj,rfl⟩
    · exact facts.unique p old.1 q prev.1 same eq
    · exact (fresh p old.1 same).elim
    · exact (fresh q prev.1 same.symm).elim
    · rcases lt_trichotomy i j with lt | rfl | gt
      · exact (rj.2 i lt eq).elim
      · rfl
      · exact (ri.2 j gt eq.symm).elim

  · intro p hp
    have extend (i : Fin L.length) (eq : L.get i = p.1)
        (first : ∀ j < i, ¬ L.get j ≤ mlcm p.1 p.2) :
        ∃ a : Fin (L ++ [v]).length, (L ++ [v]).get a = p.1 ∧
          ∀ j < a, ¬ (L ++ [v]).get j ≤ mlcm p.1 p.2 := by
      let a : Fin (L ++ [v]).length := ⟨i.val,by simp⟩
      refine ⟨a, (List.getElem_append_left i.isLt).trans eq, ?_⟩
      intro j lt dvd
      have val : j.val < i.val := lt
      have valid := val.trans i.isLt
      apply first ⟨j.val,valid⟩ val
      change (L ++ [v])[j.val] ≤ _ at dvd
      change L[j.val] ≤ mlcm p.1 p.2
      rwa [List.getElem_append_left valid] at dvd
    rcases split p hp with old | ⟨i,ret,rfl⟩
    · obtain ⟨i,eq,first⟩ := facts.first p old.1
      exact extend i eq first
    · apply extend i rfl
      intro j lt dvd
      exact ret.1 ⟨j,lt_of_le_of_ne (mlcm_le dvd (le_mlcm_right (L.get i) v)) (ret.2 j lt)⟩

private theorem QueueFacts.layer {Q : Finset (Edge r)} (old todo : List (Mono r))
    (facts : QueueFacts old Q) (sorted : (old ++ todo).Pairwise Earlier) :
    QueueFacts (old ++ todo) (insertLayer old Q todo) := by
  induction todo generalizing old Q with
  | nil => simpa [insertLayer] using facts
  | cons v vs ih =>
    have prior := (List.pairwise_append.mp sorted).2.2
    simpa [insertLayer,List.append_assoc] using ih (old ++ [v])
      (facts.insert v (fun w hw => prior w hw v List.mem_cons_self)) (by simpa using sorted)

theorem queue_facts {s : RoundState r K} {L : List (Poly K r)} (run : MatrixRun m L s)
    (sorted : (headsOf m s.rows).Pairwise Earlier) : QueueFacts (headsOf m s.rows) s.queue := by
  induction run with
  | start =>
    exact QueueFacts.layer [] _ (by constructor <;> simp) sorted
  | @step s d prev B _ _ ih =>
    have sort : (headsOf m s.rows ++ headsOf m B.newRows).Pairwise Earlier := by
      simpa [MatrixRound.next,headsOf] using sorted
    have prevFacts := ih (List.pairwise_append.mp sort).1
    simpa [MatrixRound.next,headsOf] using QueueFacts.layer _ _
      (prevFacts.subset (sdiff_subset (t := selectedEdges s d))) sort

private theorem low_generator {s : RoundState r K} {L : List (Poly K r)} {I}
    (run : MatrixRun m L s) (input : Input m I L)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg) {v : Mono r}
    (hv : SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) v) (low : v.deg < d) :
    v ∈ headsOf m s.rows := by
  obtain ⟨f,ideal,hom,nz,eq⟩ := hv.1
  obtain ⟨g,hg,dvd⟩ := run.complete_skipped_degree input.distinct input.monic input.hom
    (fun e he => low.trans_le (minimum e he)) hom nz ideal
  let inv := run.invariant input.distinct input.monic input.hom
  have member : (m.degree g : Mono r) ∈ homogeneousHeads m (Ideal.span (Set.range L.get)) := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨_,inv.ideal ▸ Ideal.subset_span (Set.mem_range_self i),
      (exp_degree _).symm ▸ inv.homogeneous _ (List.get_mem ..), (inv.monic _ (List.get_mem ..)).ne_zero,rfl⟩
  exact List.mem_map.mpr ⟨g,hg,hv.2 _ member (fun i => congrFun eq i ▸ dvd i)⟩

/-- Recover all predecessors required by earliest-divisor preprocessing. -/
theorem ordered_opening {s : RoundState r K} {L : List (Poly K r)} {I}
    (run : MatrixRun m L s) (input : Input m I L)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg)
    (sorted : (headsOf m s.rows).Pairwise Earlier)
    (minimal : ∀ u ∈ headsOf m s.rows, SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) u)
    (older : ∀ u ∈ headsOf m s.rows, u.deg < d) :
    SparseRow.OrderedOpening (homogeneousHeads m (Ideal.span (Set.range L.get))) (headsOf m s.rows).get := by
  refine ⟨fun i => minimal _ (List.get_mem ..), ?_⟩
  intro a g hg pre
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp (low_generator run input minimum hg
    ((pre.elim Nat.le_of_lt (fun h => h.1.le)).trans_lt (older _ (List.get_mem ..))))
  refine ⟨b, ?_, hb⟩
  rcases lt_trichotomy b a with less | rfl | greater
  · exact less
  · exact (earlier_ne pre hb.symm).elim
  · have rev := sorted.rel_get_of_lt greater
    rw [hb] at rev
    rcases pre with deg | ⟨deg,lt⟩ <;> rcases rev with other | ⟨other,gt⟩
    all_goals first | omega | exact (dlt_asymm lt gt).elim

/-- Instantiate the two chain filters for the actual selected edges. Any
third minimal head of small enough degree is already present by completion. -/
noncomputable def selectedUpdate {s : RoundState r K} {L : List (Poly K r)} {I}
    (run : MatrixRun m L s) (input : Input m I L)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg)
    (hJ : SquareStaircase (homogeneousHeads m (Ideal.span (Set.range L.get))))
    (sorted : (headsOf m s.rows).Pairwise Earlier)
    (minimal : ∀ u ∈ headsOf m s.rows, SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) u) :
    GMUpdate r where
  J := homogeneousHeads m (Ideal.span (Set.range L.get))
  gen := {g | SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) g}
  Sel e := if e = d then ↑(selectedEdges s d) else ∅
  hstable := by intro w hw t c hct ht; exact almostRevlex_strongly_stable hJ.1 hJ.2.1 hw hct ht
  hgen_mem := by intro g h; exact h.1
  hgen_min := by intro g v hg hv le; exact hv.2 _ hg.1 le
  hgen_div := by intro w hw; exact exists_minimal_divisor hw
  hsel_gen := by
    intro e u v hp
    split at hp <;> rename_i eq
    · have mem := (mem_filter.mp hp).1
      have ends := (run.invariant input.distinct input.monic input.hom).queue.1 _ mem
      exact ⟨minimal _ ends.1,minimal _ ends.2,earlier_ne ((queue_facts run sorted).order _ mem)⟩
    · exact False.elim hp
  hsel_deg := by
    intro e u v hp
    split at hp
    · next eq => exact ((mem_filter.mp hp).2).trans eq.symm
    · exact False.elim hp
  hdiscard := by
    intro e u v sel w hw _ _ dvd low
    split at sel
    · next eq =>
        apply (queue_facts run sorted).chain _ (mem_filter.mp sel).1 w _ dvd
        exact low_generator run input minimum hw (by omega)
    · exact False.elim sel



theorem ideal_degree_two (hJ : SquareStaircase J) {u : Mono r} (hu : u ∈ J) :
    2 ≤ u.deg := by
  by_contra! small
  let b := u.deg
  have eq : (standardSlice J b).card = (degSlice r b).card := by
    rw [hJ.2.2, card_degSlice]
    have cases : b = 0 ∨ b = 1 := by dsimp [b]; omega
    rcases cases with h | h <;> simp [h]
  have sets := Finset.eq_of_subset_of_card_le (filter_subset _ (degSlice r b)) eq.ge
  have mem : u ∈ standardSlice J b := (show standardSlice J b = degSlice r b from sets).symm ▸ (mem_degSlice.mpr rfl : u ∈ degSlice r b)
  exact (mem_filter.mp mem).2 hu

theorem learned_matrix_run {s : RoundState r K} {L : List (Poly K r)}
    (trace : LearnedRun m L s) : MatrixRun m L s := by
  induction trace with
  | start => exact .start
  | step _ R minimum active ih => exact ih.step R.matrix minimum active

/-- The learned echelon puts each new degree in descending grevlex order.
Degree completion identifies every inserted head with a minimal generator. -/
theorem LearnedRun.heads {L : List (Poly K r)} {s : RoundState r K} {I}
    (trace : LearnedRun m L s) (input : Input m I L)
    (grevlex : ∀ u v : Exp r, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    (quadratic : ∀ f ∈ L, (m.degree f).degree = 2) (start : (headsOf m L).Pairwise Earlier)
    (hJ : SquareStaircase (homogeneousHeads m (Ideal.span (Set.range L.get)))) :
    (headsOf m s.rows).Pairwise Earlier ∧
    ∀ g ∈ headsOf m s.rows, SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) g := by
  induction trace with
  | start =>
    refine ⟨start,?_⟩
    intro g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    have deg := (exp_degree (m.degree p)).trans (quadratic p hp)
    refine ⟨⟨p,Ideal.subset_span (List.mem_iff_get.mp hp),
      (exp_degree _).symm ▸ input.hom p hp,(input.monic p hp).ne_zero,rfl⟩,?_⟩
    intro w hw dvd
    by_contra ne
    have := degree_lt_of_proper_divisor dvd ne
    have := ideal_degree_two hJ hw
    omega
  | @step prev e hist R minimum active ih =>
    let run := learned_matrix_run hist
    let J := homogeneousHeads m (Ideal.span (Set.range L.get))
    obtain ⟨p,hp⟩ := active
    obtain ⟨pending,atDegree⟩ := mem_filter.mp hp
    have facts := queue_facts run ih.1
    have ends := (run.invariant input.distinct input.monic input.hom).queue.1 p pending
    have hv := ih.2 _ ends.2
    have ne : p.2 ≠ mlcm p.1 p.2 := fun eq =>
      earlier_ne (facts.order p pending) (hv.2 _ (ih.2 _ ends.1).1 (eq.symm ▸ le_mlcm_left p.1 p.2))
    have large := degree_lt_of_proper_divisor (le_mlcm_right p.1 p.2) ne
    have two := ideal_degree_two hJ hv.1
    have old (g) (hg : g ∈ headsOf m prev.rows) : g.deg < e := by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      rw [exp_degree]
      rcases run.older_degrees f hf with initial | past
      · rw [quadratic f initial]; omega
      · exact atDegree ▸ past p pending
    have degree (f) (hf : f ∈ R.matrix.newRows) : (m.degree f).degree = e := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hf).1
      exact R.matrix.degree i
    have newdeg (g) (hg : g ∈ headsOf m R.matrix.newRows) : g.deg = e := by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      exact (exp_degree _).trans (degree f hf)
    have desc := (ResidualEchelon.extract_spec m (R.targets.map
      (fun t => sweep R.symbolic.reducers (t.row m prev.rows)))).2.1
    rw [R.output] at desc
    have ordered : (headsOf m R.matrix.newRows).Pairwise Earlier := by
      apply List.pairwise_map.mpr
      apply desc.imp_of_mem
      intro f g hf hg lt
      have eq := (degree g hg).trans (degree f hf).symm
      exact Or.inr ⟨(exp_degree _).trans (eq.symm.trans (exp_degree _).symm),grevlex _ _ eq lt⟩
    change (headsOf m (prev.rows ++ R.matrix.newRows)).Pairwise Earlier ∧ _
    rw [show headsOf m (prev.rows ++ R.matrix.newRows) = _ from List.map_append]
    constructor
    · exact List.pairwise_append.mpr ⟨ih.1,ordered,fun a ha b hb => Or.inl ((newdeg b hb) ▸ old a ha)⟩
    · intro g hg
      change g ∈ headsOf m (prev.rows ++ R.matrix.newRows) at hg
      rw [show headsOf m (prev.rows ++ R.matrix.newRows) = _ from List.map_append] at hg
      rcases List.mem_append.mp hg with old | fresh
      · exact ih.2 g old
      · exact ((run.new_minimal R.matrix input.distinct input.monic input.hom ⟨p,hp⟩ minimum
          (newdeg g fresh)).mp fresh).1


/-- Properties used by the two square cost stages at a nonempty opening. -/
structure BatchOpening (J : Set (Mono r)) (heads : List (Mono r)) (edges : Finset (Edge r))
    (d : ℕ) : Prop where
  ordered : SparseRow.OrderedOpening J heads.get
  distinctHeads : heads.Nodup
  older : ∀ g ∈ heads, g.deg < d
  completeBelow : ∀ g, SquareMQ.Minimal J g → g.deg < d → g ∈ heads
  right_mem : ∀ p ∈ edges, p.2 ∈ heads
  first : ∀ p ∈ edges, ∃ a : Fin heads.length, heads.get a = p.1 ∧
    ∀ j < a, ¬ heads.get j ≤ mlcm p.1 p.2
  classify : ∀ p ∈ edges, p.2.deg + 1 = d ∧ ∃ i l : Fin r, i < l ∧ 0 < p.2 l ∧
    inLevel (l.val+1) p.2 ∧ mlcm p.1 p.2 = AffineReturns.timesVar p.2 i
  unique : ∀ p ∈ edges, ∀ q ∈ edges, p.2 = q.2 → mlcm p.1 p.2 = mlcm q.1 q.2 → p = q

theorem BatchOpening.seed {J : Set (Mono r)} {heads edges} (O : BatchOpening J heads edges d)
    {p} (hp : p ∈ edges) : Seed J d (mlcm p.1 p.2) := by
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp (O.right_mem p hp)
  obtain ⟨degree,i,l,lt,pos,_,shape⟩ := O.classify p hp
  exact Or.inr ⟨p.2,ha ▸ O.ordered.minimal a,degree,i,l,lt,pos,shape⟩

/-- Extract the pricing hypotheses from a regular quadratic input and its
recorded homogeneous run, including the actual tie-broken seed pairs. -/
theorem quadratic_batch_opening (F : List (Poly K r))
    (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2)))
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp r, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    {s : RoundState r K} (trace : LearnedRun m (ResidualEchelon.extract m (F.map (homogeneousComponent 2))) s)
    (active : (selectedEdges s d).Nonempty)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg) :
    let L := ResidualEchelon.extract m (F.map (homogeneousComponent 2))
    let J := homogeneousHeads m (Ideal.span (Set.range L.get))
    SquareStaircase J → 3 ≤ d ∧ BatchOpening J (headsOf m s.rows) (selectedEdges s d) d := by
  intro L J hJ
  let Q := F.map (homogeneousComponent 2)
  let input := (quadratic_opening (m := m) graded F quad reg).2.2
  have quadratic (f) (hf : f ∈ L) : (m.degree f).degree = 2 := by
    have h : f.IsHomogeneous 2 := ((ResidualEchelon.extract_spec m Q).2.2
      (homogeneousSubmodule (Fin r) K 2)).mpr (by
        intro q hq; obtain ⟨g,_,rfl⟩ := List.mem_map.mp hq
        exact homogeneousComponent_isHomogeneous 2 g) f hf
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
      h (m.coeff_degree_ne_zero_iff.mpr (input.monic f hf).ne_zero)
  have start : (headsOf m L).Pairwise Earlier := by
    apply List.pairwise_map.mpr
    apply (ResidualEchelon.extract_spec m Q).2.1.imp_of_mem
    intro f g hf hg lt
    have eq := (quadratic g hg).trans (quadratic f hf).symm
    exact Or.inr ⟨(exp_degree _).trans (eq.symm.trans (exp_degree _).symm),grevlex _ _ eq lt⟩
  obtain ⟨sorted,minimal⟩ := trace.heads input grevlex quadratic start hJ
  let run := learned_matrix_run trace
  let facts := queue_facts run sorted
  have hd : 3 ≤ d := by
    obtain ⟨p,hp⟩ := active
    obtain ⟨pending,degree⟩ := mem_filter.mp hp
    obtain ⟨a,eq,_⟩ := facts.first p pending
    have left := minimal p.1 (eq ▸ List.get_mem _ a)
    have right := minimal p.2 (facts.right_mem p pending)
    have proper : p.2 ≠ mlcm p.1 p.2 := by
      intro same
      exact earlier_ne (facts.order p pending) (right.2 _ left.1 (same ▸ le_mlcm_left _ _))
    have lt := degree_lt_of_proper_divisor (le_mlcm_right _ _) proper
    have two := ideal_degree_two hJ right.1
    omega
  refine ⟨hd,?_⟩
  have older (g) (hg : g ∈ headsOf m s.rows) : g.deg < d := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    rw [exp_degree]
    rcases run.older_degrees f hf with initial | prior
    · rw [quadratic f initial]; omega
    · obtain ⟨q,hq⟩ := active
      exact (mem_filter.mp hq).2 ▸ prior q (mem_filter.mp hq).1
  refine ⟨ordered_opening run input minimum sorted minimal older,sorted.imp earlier_ne,older,
    fun _ => low_generator run input minimum,
    fun p hp => facts.right_mem p (mem_filter.mp hp).1,fun p hp => facts.first p (mem_filter.mp hp).1,?_,
    fun p hp q hq => facts.unique p (mem_filter.mp hp).1 q (mem_filter.mp hq).1⟩
  intro p hp
  let G := selectedUpdate run input minimum hJ sorted minimal
  have sel : (p.1,p.2) ∈ G.Sel d := by simpa [G,selectedUpdate] using hp
  have order := facts.order p (mem_filter.mp hp).1
  obtain ⟨degree,i,shape,t,lt,pos⟩ := type_one_later G sel
    (order.elim Nat.le_of_lt (fun h => h.1.le))
    (fun eq => order.elim (fun h => (h.ne eq).elim) (fun h => Or.inl h.2))
  let supp := univ.filter fun j => 0 < p.2 j
  have ht : t ∈ supp := mem_filter.mpr ⟨mem_univ _,pos⟩
  let l := supp.max' ⟨t,ht⟩
  refine ⟨degree,i,l,lt_of_lt_of_le lt (supp.le_max' _ ht),
    (mem_filter.mp (supp.max'_mem _)).2,?_,shape⟩
  intro j high
  by_contra nonzero
  have le : j ≤ l := supp.le_max' _ (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero nonzero⟩)
  omega

theorem BatchOpening.degree_le {J : Set (Mono r)} {heads edges} (O : BatchOpening J heads edges d)
    (hJ : SquareStaircase J) (active : edges.Nonempty) : d ≤ r+2 := by
  obtain ⟨p,hp⟩ := active
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (O.right_mem p hp)
  have mg : SquareMQ.Minimal J p.2 := eq ▸ O.ordered.minimal i
  let t := p.2.trunc (p.2.deg-1)
  have dt : t.deg = p.2.deg-1 := by simp [t]
  have two := ideal_degree_two hJ mg.1
  have std : t ∉ J := by intro bad; rw [mg.2 t bad (trunc_le _ _)] at dt; omega
  have pos : 0 < (standardSlice J t.deg).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_degSlice.mpr rfl,std⟩⟩
  rw [hJ.2.2] at pos
  have cap : t.deg ≤ r := by by_contra! above; rw [Nat.choose_eq_zero_of_lt above] at pos; omega
  have deg := (O.classify p hp).1
  omega

/-- Projection identifies the full ordered list and the selected edge set,
so learning and replay use the very same classification. -/
theorem Matches.batch_opening {a h : RoundState r K} (M : Matches a h)
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    {J} (O : BatchOpening J (headsOf m h.rows) (selectedEdges h d) d) :
    BatchOpening J (headsOf m a.rows) (selectedEdges a d) d := by
  have heads : headsOf m a.rows = headsOf m h.rows := by
    rw [← M.rows]; simp [headsOf,List.map_map,Function.comp_def,head_top graded]
  have edges : selectedEdges a d = selectedEdges h d := by simp [selectedEdges,M.queue]
  rwa [heads,edges]

end F4Support.AffineReturns.SquareReplay
