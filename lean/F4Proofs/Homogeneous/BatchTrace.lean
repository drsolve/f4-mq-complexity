import F4Proofs.Homogeneous.SymbolicBatch

namespace F4Support.DegreeCompletion

open MvPolynomial Pairs AffineReturns Finset

variable {K : Type*} [Field K] {r : ℕ}

theorem exp_degree (u : Exp r) : Mono.deg (u : Mono r) = u.degree := by
  classical
  unfold Mono.deg
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ out => Finsupp.notMem_support_iff.mp out)

structure RoundState (r : ℕ) (K : Type*) [Field K] where
  rows : List (MvPolynomial (Fin r) K)
  queue : Finset (Edge r)
  processed : Set (PolyPair r K)

variable (m : MonomialOrder (Fin r))

noncomputable def headsOf (L : List (MvPolynomial (Fin r) K)) : List (Mono r) :=
  L.map fun f => (m.degree f : Mono r)

noncomputable def pairHeads (p : PolyPair r K) : Edge r := (m.degree p.1,m.degree p.2)

noncomputable def selectedEdges (s : RoundState r K) (d : ℕ) :=
  s.queue.filter fun e => (mlcm e.1 e.2).deg = d

def selectedRows (s : RoundState r K) (d : ℕ) : Set (PolyPair r K) :=
  {p | p.1 ∈ s.rows ∧ p.2 ∈ s.rows ∧ pairHeads m p ∈ selectedEdges s d}

variable {m}

theorem labels_list (L : List (MvPolynomial (Fin r) K)) (g : Label (Fin r) K) :
    g ∈ oldLabels m L.get ↔ ∃ f ∈ L, (m.degree f,f) = g := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.get_mem ..,rfl⟩
  · rintro ⟨f,h,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,rfl⟩

/-- The data read off one ordinary echelonization. The input space and
selection are fixed by the state, including recursive symbolic preprocessing. -/
structure MatrixRound (m : MonomialOrder (Fin r)) (s : RoundState r K) (d : ℕ) where
  columns : SliceColumns m d
  out : List (MvPolynomial (Fin r) K)
  monic : ∀ i, m.Monic (out.get i)
  degree : ∀ i, (m.degree (out.get i)).degree = d
  distinct : Function.Injective (fun i => columns.index (m.degree (out.get i)))
  bound : ℕ
  fits : ∀ i, columns.index (m.degree (out.get i)) < bound
  spanRows : below (K := K) out.get (fun i => columns.index (m.degree (out.get i))) bound =
    Submodule.span K (matrixRows m s.rows.get (pairSeeds m (selectedRows m s d)))

namespace MatrixRound
variable {s : RoundState r K} {d : ℕ} (B : MatrixRound m s d)

noncomputable def newRows := B.out.filter fun f =>
  decide (¬ ∃ g ∈ s.rows, m.degree g ≤ m.degree f)

noncomputable def next : RoundState r K where
  rows := s.rows ++ B.newRows
  queue := insertLayer (headsOf m s.rows) (s.queue \ selectedEdges s d) (headsOf m B.newRows)
  processed := s.processed ∪ selectedRows m s d

private theorem keep_labels (old : ∀ i, m.Monic (s.rows.get i)) :
    let b := batchOfMatrix m s.rows.get _ B.columns old B.out.get B.monic B.degree
      B.distinct B.bound B.fits B.spanRows
    oldLabels m s.rows.get ∪ b.retained ⊆ oldLabels m B.next.rows.get := by
  intro b g hg
  apply (labels_list _ _).mpr
  rcases hg with prev | ⟨i,irreducible,rfl⟩
  · obtain ⟨f,hf,eq⟩ := (labels_list _ _).mp prev
    exact ⟨f,List.mem_append_left _ hf,eq⟩
  · refine ⟨_,List.mem_append_right _ (List.mem_filter.mpr ⟨List.get_mem ..,decide_eq_true ?_⟩),rfl⟩
    rintro ⟨v,hv,dvd⟩
    exact irreducible ⟨(m.degree v,v),(labels_list _ _).mpr ⟨v,hv,rfl⟩,dvd⟩

end MatrixRound

def Resolved (m : MonomialOrder (Fin r)) (s : RoundState r K) :=
  ∀ p ∈ s.processed, m.sPolynomial p.1 p.2 ∈ lowerMultiples m (oldLabels m s.rows.get) (pairLcm m p)

theorem MatrixRound.preserves {s : RoundState r K} {d : ℕ} (B : MatrixRound m s d)
    (old : ∀ f ∈ s.rows, m.Monic f) (before : Resolved m s) :
    (∀ f ∈ B.next.rows, m.Monic f) ∧ Resolved m B.next := by
  classical
  have hm : ∀ i, m.Monic (s.rows.get i) := fun i => old _ (List.get_mem ..)
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact old f h
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp h).1
      exact B.monic i
  · intro p hp
    rcases hp with prev | sel
    · have inc : oldLabels m s.rows.get ⊆ oldLabels m B.next.rows.get := fun g hg =>
        B.keep_labels hm (Or.inl hg)
      simpa using lowerMultiples_lift m inc 0 (before p prev)
    · obtain ⟨l,r,h⟩ := sel
      have hd := (mem_filter.mp h).2
      have eq : (mlcm (pairHeads m p).1 (pairHeads m p).2).deg = (pairLcm m p).degree :=
        exp_degree (pairLcm m p)
      have rep := selected_sPolynomial m s.rows.get B.columns hm B.out.get B.monic B.degree
        B.distinct B.bound B.fits B.spanRows ⟨l,r,h⟩ (eq ▸ hd) (old _ l) (old _ r)
      simpa using lowerMultiples_lift m (B.keep_labels hm) 0 rep

def QueueValid (m : MonomialOrder (Fin r)) (s : RoundState r K) : Prop :=
  let heads := headsOf m s.rows
  (∀ p ∈ s.queue, p.1 ∈ heads ∧ p.2 ∈ heads) ∧
    Covers heads (↑s.queue ∪ pairHeads m '' s.processed)

private theorem insert_sweep (old todo : List (Mono r)) (pending : Finset (Edge r))
    (donePairs : Set (Edge r)) (valid : ∀ p ∈ pending, p.1 ∈ old ∧ p.2 ∈ old)
    (before : Covers old (↑pending ∪ donePairs)) :
    let q := insertLayer old pending todo
    (∀ p ∈ q, p.1 ∈ old ++ todo ∧ p.2 ∈ old ++ todo) ∧ Covers (old ++ todo) (↑q ∪ donePairs) := by
  classical
  induction todo generalizing old pending with
  | nil => simpa [insertLayer] using And.intro valid before
  | cons v vs ih =>
    have endpoints : ∀ p ∈ insertQueue old.get v pending,
        p.1 ∈ old ++ [v] ∧ p.2 ∈ old ++ [v] := by
      intro p hp
      rcases mem_union.mp hp with save | add
      · obtain ⟨l,r⟩ := valid p (mem_filter.mp save).1
        simp [l,r]
      · obtain ⟨i,_,rfl⟩ := mem_image.mp add
        simp
    simpa [insertLayer,List.append_assoc] using ih (old ++ [v]) _ endpoints
      (covers_insert old v pending donePairs valid before)

theorem MatrixRound.queueValid {s : RoundState r K} {d : ℕ} (B : MatrixRound m s d)
    (prev : QueueValid m s) : QueueValid m B.next := by
  classical
  have images : pairHeads m '' selectedRows m s d = (↑(selectedEdges s d) : Set _) := by
    ext e
    constructor
    · rintro ⟨p,h,rfl⟩
      exact h.2.2
    · intro he
      obtain ⟨l,r⟩ := prev.1 e (mem_filter.mp he).1
      obtain ⟨f,hf,lf⟩ := List.mem_map.mp l
      obtain ⟨g,hg,rg⟩ := List.mem_map.mp r
      have eq : pairHeads m (f,g) = e := Prod.ext lf rg
      exact ⟨(f,g),⟨hf,hg,eq ▸ he⟩,eq⟩
  have cov := covers_process prev.2 (selectedEdges s d) (filter_subset ..)
  have sweep := insert_sweep (headsOf m s.rows) (headsOf m B.newRows) _
    (↑(selectedEdges s d) ∪ pairHeads m '' s.processed)
    (fun p h => prev.1 p (mem_sdiff.mp h).1) cov
  simpa [QueueValid,MatrixRound.next,headsOf,List.map_append,Set.image_union,images,
    Set.union_comm (pairHeads m '' s.processed)] using sweep

/-- Start with the queue obtained by inserting the input echelon heads. -/
noncomputable def initialState (m : MonomialOrder (Fin r)) (L : List (MvPolynomial (Fin r) K)) :
    RoundState r K := ⟨L,insertLayer [] ∅ (headsOf m L),∅⟩

theorem initial_queue_valid (L : List (MvPolynomial (Fin r) K)) : QueueValid m (initialState m L) := by
  simpa [QueueValid,initialState] using insert_sweep [] (headsOf m L) ∅ ∅
    (by simp) (by simpa using (covers_empty (r := r)))

private theorem degree_term {v : MvPolynomial (Fin r) K} {d : ℕ} (hv : v.IsHomogeneous d)
    {a : Exp r} (ha : a ∈ v.support) : a.degree = d := by
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hv (mem_support_iff.mp ha)

theorem homogeneous_half {f : MvPolynomial (Fin r) K}
    (h : f.IsHomogeneous (m.degree f).degree) {T : Exp r} (div : m.degree f ≤ T) :
    (halfRow m f T).IsHomogeneous T.degree := by
  have eq := congrArg Finsupp.degree (tsub_add_cancel_of_le div)
  rw [map_add] at eq
  exact eq ▸ (isHomogeneous_monomial (1 : K) (rfl : (T-m.degree f).degree = _)).mul h

/-- Every recursively present column has the seed degree when all stored rows are homogeneous. -/
theorem homogeneous_present_degree {s : RoundState r K} {d : ℕ} {seed : Set (MvPolynomial (Fin r) K)}
    (old : ∀ f ∈ s.rows, f.IsHomogeneous (m.degree f).degree) (starts : ∀ {v}, v ∈ seed → v.IsHomogeneous d)
    {T : Exp r} (present : presentColumn m s.rows.get seed T) : T.degree = d := by
  rw [← exp_degree]
  unfold presentColumn at present
  generalize he : (T : Mono r) = u at present ⊢
  clear he
  induction present with
  | seed h =>
    obtain ⟨v,hv,a,ha,rfl⟩ := h
    exact (exp_degree a).trans (degree_term (starts hv) ha)
  | @reduce u j t _ div _ ht ih =>
    obtain ⟨a,ha,rfl⟩ := ht
    have tail := degree_term (old _ (List.get_mem s.rows j)) ha
    have diff := deg_mdiv div
    have sum : (Pairs.mdiv u (m.degree (s.rows.get j)) + (a : Mono r)).deg =
        (Pairs.mdiv u (m.degree (s.rows.get j))).deg + Mono.deg a := Finset.sum_add_distrib
    rw [sum,exp_degree,tail,← exp_degree]
    omega

/-- All symbolic multiples and all echelon outputs stay in the homogeneous
input slice and in the old ideal, including rows added by recursive tails. -/
theorem MatrixRound.output_mem {s : RoundState r K} {d : ℕ} (B : MatrixRound m s d)
    (old : ∀ f ∈ s.rows, f.IsHomogeneous (m.degree f).degree) (i : Fin B.out.length) :
    (B.out.get i).IsHomogeneous d ∧ B.out.get i ∈ Ideal.span (Set.range s.rows.get) := by
  let seed := pairSeeds m (selectedRows m s d)
  let I := Ideal.span (Set.range s.rows.get)
  have inIdeal {f} (mem : f ∈ s.rows) (T) : halfRow m f T ∈ I := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
  have seedOK {v} (hv : v ∈ seed) : v.IsHomogeneous d ∧ v ∈ I := by
    obtain ⟨p,⟨l,r,h⟩,eq⟩ := hv
    have hd : (pairLcm m p).degree = d := (exp_degree _).symm.trans (mem_filter.mp h).2
    rcases eq with rfl | rfl
    · exact ⟨hd ▸ homogeneous_half (old _ l) (le_sup_left : m.degree p.1 ≤ pairLcm m p),inIdeal l _⟩
    · exact ⟨hd ▸ homogeneous_half (old _ r) (le_sup_right : m.degree p.2 ≤ pairLcm m p),inIdeal r _⟩
  have matrix : Submodule.span K (matrixRows m s.rows.get seed) ≤
      homogeneousSubmodule (Fin r) K d ⊓ I.restrictScalars K := by
    apply Submodule.span_le.mpr
    rintro v (h | ⟨T,h,j,div,_,rfl⟩)
    · exact seedOK h
    · exact ⟨homogeneous_present_degree old (fun hv => (seedOK hv).1) h ▸ homogeneous_half (old _ (List.get_mem ..)) div,inIdeal (List.get_mem ..) _⟩
  apply matrix
  rw [← B.spanRows]
  exact Submodule.subset_span ⟨i,B.fits i,rfl⟩

theorem MatrixRound.ideal_eq {s : RoundState r K} {d : ℕ} (B : MatrixRound m s d)
    (old : ∀ f ∈ s.rows, f.IsHomogeneous (m.degree f).degree) :
    Ideal.span (Set.range B.next.rows.get) = Ideal.span (Set.range s.rows.get) := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    rcases List.mem_append.mp (List.get_mem B.next.rows i) with prev | added
    · exact Ideal.subset_span (List.mem_iff_get.mp prev)
    · obtain ⟨j,eq⟩ := List.mem_iff_get.mp (List.mem_filter.mp added).1
      exact eq ▸ (B.output_mem old j).2
  · rintro _ ⟨i,rfl⟩
    apply Ideal.subset_span
    exact List.mem_iff_get.mp (List.mem_append_left _ (List.get_mem s.rows i))

theorem sweep_high (old todo : List (Mono r)) (q : Finset (Edge r)) (d : ℕ)
    (above : ∀ p ∈ q, d < (mlcm p.1 p.2).deg) (nd : todo.Nodup)
    (deg : ∀ v ∈ todo, v.deg = d) (fresh : ∀ v ∈ todo, ∀ u ∈ old, ¬ u ≤ v) :
    ∀ p ∈ insertLayer old q todo, d < (mlcm p.1 p.2).deg := by
  classical
  induction todo generalizing old q with
  | nil => exact above
  | cons v vs ih =>
    apply ih (old ++ [v]) (insertQueue old.get v q) _ (List.nodup_cons.mp nd).2
      (fun w h => deg w (List.mem_cons_of_mem _ h))
    · intro w hw u hu le
      rcases List.mem_append.mp hu with prev | new
      · exact fresh w (List.mem_cons_of_mem _ hw) u prev le
      · have uv : u = v := by simpa using new
        subst u
        by_cases eq : v = w
        · exact (List.nodup_cons.mp nd).1 (eq ▸ hw)
        · have lt := SquareMQ.degree_lt_of_proper_divisor le eq
          rw [deg _ (.head _),deg _ (List.mem_cons_of_mem _ hw)] at lt
          exact lt.false
    · intro p hp
      rcases mem_union.mp hp with prev | added
      · exact above _ (mem_filter.mp prev).1
      · obtain ⟨i,_,rfl⟩ := mem_image.mp added
        rw [← deg _ (.head _)]
        apply SquareMQ.degree_lt_of_proper_divisor (le_mlcm_right _ _)
        intro eq
        exact fresh v (.head _) _ (List.get_mem ..) (eq ▸ le_mlcm_left _ _)

theorem MatrixRound.output_heads_nodup {s : RoundState r K} {d : ℕ} (B : MatrixRound m s d) :
  (headsOf m B.out).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j eq
  let ix (k : Fin (headsOf m B.out).length) : Fin B.out.length :=
    ⟨k.val,by simpa [headsOf] using k.isLt⟩
  have heads : (m.degree (B.out.get (ix i)) : Mono r) = m.degree (B.out.get (ix j)) := by
    simpa [headsOf,ix] using eq
  exact Fin.ext (congrArg (fun x : Fin B.out.length => x.val) (B.distinct (a₁ := ix i) (a₂ := ix j)
    (congrArg B.columns.index (Finsupp.ext (congrFun heads)))))

/-- Processing the whole minimum degree leaves no pair of that degree:
every retained pivot is fresh and all newly created lcms are strictly higher. -/
theorem MatrixRound.queue_above {s : RoundState r K} {d : ℕ} (B : MatrixRound m s d)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg) :
    ∀ p ∈ B.next.queue, d < (mlcm p.1 p.2).deg := by
  classical
  have nd := B.output_heads_nodup
  apply sweep_high
  · intro p hp
    obtain ⟨mem,unselected⟩ := mem_sdiff.mp hp
    exact lt_of_le_of_ne (minimum _ mem) (fun eq => unselected (mem_filter.mpr ⟨mem,eq.symm⟩))
  · exact nd.sublist ((List.filter_sublist ..).map _)
  · intro v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hf).1
    exact (exp_degree _).trans (B.degree i)
  · intro v hv u hu le
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    exact (of_decide_eq_true (List.mem_filter.mp hf).2) ⟨g,hg,le⟩

/-- Finite runs start with the input echelon rows and insert each batch in order. -/
inductive MatrixRun (m : MonomialOrder (Fin r)) (L : List (MvPolynomial (Fin r) K)) :
    RoundState r K → Prop where
  | start : MatrixRun m L (initialState m L)
  | step {s d} : MatrixRun m L s → (B : MatrixRound m s d) →
      (∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg) → (selectedEdges s d).Nonempty → MatrixRun m L B.next

structure RunInvariant (m : MonomialOrder (Fin r)) (L : List (MvPolynomial (Fin r) K))
    (s : RoundState r K) : Prop where
  queue : QueueValid m s
  resolved : Resolved m s
  endpoints : ∀ p ∈ s.processed, p.1 ∈ s.rows ∧ p.2 ∈ s.rows
  unique : Set.InjOn m.degree {f | f ∈ s.rows}
  monic : ∀ f ∈ s.rows, m.Monic f
  homogeneous : ∀ f ∈ s.rows, f.IsHomogeneous (m.degree f).degree
  ideal : Ideal.span (Set.range s.rows.get) = Ideal.span (Set.range L.get)

theorem MatrixRun.invariant {s : RoundState r K} {L : List (MvPolynomial (Fin r) K)}
    (run : MatrixRun m L s) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (one : ∀ f ∈ L, m.Monic f) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree) :
    RunInvariant m L s := by
  induction run with
  | start => exact ⟨initial_queue_valid _,fun _ h => h.elim,fun _ h => h.elim,distinct,one,hom,rfl⟩
  | @step s d _ B _ _ ih =>
    obtain ⟨monic,resolved⟩ := B.preserves ih.monic ih.resolved
    refine ⟨B.queueValid ih.queue,resolved,?_,?_,monic,?_,(B.ideal_eq ih.homogeneous).trans ih.ideal⟩
    · intro p hp
      have both : p.1 ∈ s.rows ∧ p.2 ∈ s.rows := by
        rcases hp with prev | sel
        · exact ih.endpoints _ prev
        · exact ⟨sel.1,sel.2.1⟩
      exact ⟨List.mem_append_left _ both.1,List.mem_append_left _ both.2⟩
    · intro f hf g hg eq
      have exclude {a b} (ha : a ∈ B.newRows) (hb : b ∈ s.rows) (same : m.degree a = m.degree b) : False :=
        (of_decide_eq_true (List.mem_filter.mp ha).2) ⟨b,hb,same.ge⟩
      rcases List.mem_append.mp hf with hf | hf <;> rcases List.mem_append.mp hg with hg | hg
      · exact ih.unique hf hg eq
      · exact (exclude hg hf eq.symm).elim
      · exact (exclude hf hg eq).elim
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hf).1
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hg).1
        exact congrArg B.out.get (B.distinct (congrArg B.columns.index eq))
    · intro f hf
      rcases List.mem_append.mp hf with prev | added
      · exact ih.homogeneous _ prev
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp added).1
        rw [B.degree i]
        exact (B.output_mem ih.homogeneous i).1

/-- Every pending lcm strictly exceeds the degree of each previously added
row. Selecting an edge witnesses the previous minimum at each induction step. -/
theorem MatrixRun.older_degrees {s : RoundState r K} {L : List (MvPolynomial (Fin r) K)}
    (run : MatrixRun m L s) :
    ∀ f ∈ s.rows, f ∈ L ∨ ∀ p ∈ s.queue, (m.degree f).degree < (mlcm p.1 p.2).deg := by
  induction run with
  | start => exact fun f hf => Or.inl hf
  | @step s d _ B minimum batch ih =>
    intro f hf
    have later := B.queue_above minimum
    rcases List.mem_append.mp hf with prev | new
    · rcases ih f prev with input | older
      · exact Or.inl input
      · obtain ⟨edge,h⟩ := batch
        obtain ⟨pend,eq⟩ := mem_filter.mp h
        exact Or.inr (fun p hp => (eq ▸ older _ pend).trans (later p hp))
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp new).1
      exact Or.inr (fun p hp => (B.degree i).trans_lt (later p hp))

end F4Support.DegreeCompletion
