import F4Proofs.Affine.SquareReplayStage
import F4Proofs.Affine.SquareStageDimensions

namespace F4Support.AffineReturns.SquareReplay

open Finset Mono Pairs SquareMQ SparseRow MvPolynomial DegreeCompletion
open scoped Classical

variable {K : Type*} [Field K] {n d : ℕ} {m : MonomialOrder (Fin (n+1))}
  {J : Set (Mono (n+1))}

private noncomputable def rowAt (m : MonomialOrder (Fin (n+1))) (rows : List (Poly K (n+1)))
    (g : Mono (n+1)) : Poly K (n+1) := by
  classical
  exact if h : ∃ f ∈ rows, (m.degree f : Mono (n+1)) = g then h.choose else 0

private theorem rowAt_spec {rows : List (Poly K (n+1))} {g} (hg : g ∈ headsOf m rows) :
    rowAt m rows g ∈ rows ∧ (m.degree (rowAt m rows g) : Mono (n+1)) = g := by
  have witness := List.mem_map.mp hg
  simpa only [rowAt,dif_pos witness] using witness.choose_spec

noncomputable def columnLabels (cols : Finset (Exp (n+1))) : Finset (Mono (n+1)) :=
  cols.map Finsupp.equivFunOnFinite.toEmbedding

/-- One actual symbolic matrix, a group of distinct selected right halves,
and the pivot indices visited by its sweep. -/
structure CostedRound (m : MonomialOrder (Fin (n+1))) (K : Type*) [Field K]
    (J : Set (Mono (n+1))) (d : ℕ) where
  state : RoundState (n+1) K
  ideal : Ideal (Poly K (n+1))
  symbolic : SymbolicBatch m state.rows.get ideal (pairSeeds m (selectedRows m state d)) d
  opening : BatchOpening J (headsOf m state.rows) (selectedEdges state d) d
  distinct : Set.InjOn m.degree {f | f ∈ state.rows}
  terms : ∀ f ∈ state.rows, ∀ t ∈ f.support, RowTerm J (m.degree f) t
  degrees : ℕ → Finset ℕ
  allowed : ∀ f ∈ state.rows, ∀ t ∈ f.support, Mono.deg (t : Mono (n+1)) ∈ degrees (Mono.deg (m.degree f))
  layers : Finset ℕ
  layer : ∀ u ∈ symbolic.cols, Mono.deg (u : Mono (n+1)) ∈ layers
  targets : List ↥(selectedEdges state d)
  unique : targets.Nodup
  used : List (Reducer K (n+1))
  kept : used.Sublist symbolic.reducers

namespace CostedRound

variable (R : CostedRound m K J d)

noncomputable abbrev cols := columnLabels R.symbolic.cols
noncomputable abbrev heads := headsOf m R.state.rows
noncomputable abbrev pivots := pivotSet R.cols R.heads.get
noncomputable abbrev pivot := pivotLabel R.cols R.heads.get
noncomputable abbrev stored := rowAt m R.state.rows
noncomputable abbrev reducer := reducerProducts (R.stored ∘ R.heads.get) R.heads.get R.pivot
  (firstAt R.cols R.heads.get)
noncomputable abbrev raw (e : ↥(selectedEdges R.state d)) : Poly K (n+1) :=
  X (multiplier R.opening e) * R.stored e.val.2

theorem stored_eq {f : Poly K (n+1)} (hf : f ∈ R.state.rows) :
    R.stored (m.degree f) = f := by
  obtain ⟨hr,eq⟩ := rowAt_spec (m := m) (List.mem_map.mpr ⟨f,hf,rfl⟩ :
    (m.degree f : Mono (n+1)) ∈ R.heads)
  exact R.distinct hr hf (Finsupp.ext (congrFun eq))

theorem stored_spec {g : Mono (n+1)} (hg : g ∈ R.heads) :
    R.stored g ∈ R.state.rows ∧ (m.degree (R.stored g) : Mono (n+1)) = g := rowAt_spec hg

private theorem reducer_pivot (q : Reducer K (n+1)) (hq : q ∈ R.used) : (q.1 : Mono (n+1)) ∈ R.pivots := by
  obtain ⟨present,i,dvd,_,_⟩ := (R.symbolic.reducer_iff ..).mp (R.kept.subset hq)
  let j : Fin R.heads.length := ⟨i.val,by simp [headsOf]⟩
  exact mem_pivotSet.mpr ⟨mem_map.mpr ⟨_,(R.symbolic.present _).mpr present,rfl⟩,j,by
    simpa [j,headsOf,List.get_eq_getElem] using dvd⟩

noncomputable def index (q : {q // q ∈ R.used}) : Fin R.pivots.card :=
  R.pivots.equivFin ⟨q.val.1,R.reducer_pivot q.val q.property⟩

noncomputable def order := R.used.attach.map R.index

theorem decoded (q : {q // q ∈ R.used}) :
    (exponentColumns R.pivot (R.index q), R.reducer (R.index q)) = q.val := by
  let k := R.index q
  have lab : R.pivot k = (q.val.1 : Mono (n+1)) :=
    congrArg Subtype.val (R.pivots.equivFin.symm_apply_apply _)
  have exp : exponentColumns R.pivot k = q.val.1 := by
    rw [exponentColumns,lab]; exact Finsupp.equivFunOnFinite.symm_apply_apply _
  obtain ⟨_,i,dvd,first,eq⟩ := (R.symbolic.reducer_iff ..).mp (R.kept.subset q.property)
  let j : Fin R.heads.length := ⟨i.val, by simp [headsOf]⟩
  let a := firstAt R.cols R.heads.get k
  let b : Fin R.state.rows.length := ⟨a.val,by simpa [headsOf] using a.isLt⟩
  have ident (x : Fin R.heads.length) : R.heads.get x =
      (m.degree (R.state.rows.get ⟨x.val,by simpa [headsOf] using x.isLt⟩) : Mono (n+1)) := by
    simp [headsOf,List.get_eq_getElem]
  obtain ⟨div,least⟩ := firstAt_spec R.cols R.heads.get k
  change R.heads.get a ≤ R.pivot k at div
  have found : a = j := by
    rcases lt_trichotomy a j with lt | same | gt
    · exact False.elim (first b lt (by rw [ident,lab] at div; exact div))
    · exact same
    · exact False.elim (least j gt (by change R.heads.get j ≤ R.pivot k; rw [ident,lab]; exact dvd))
  have head : R.heads.get a = (m.degree (R.state.rows.get i) : Mono (n+1)) := found ▸ ident j
  have cof : Finsupp.equivFunOnFinite.symm (mdiv (R.pivot k) (R.heads.get a)) =
      q.val.1 - m.degree (R.state.rows.get i) := by
    rw [lab,head]; ext x; rfl
  refine Prod.ext exp (Eq.trans ?_ eq)
  change monomial (Finsupp.equivFunOnFinite.symm (mdiv (R.pivot k) (R.heads.get a))) 1 *
    R.stored (R.heads.get a) = halfRow m (R.state.rows.get i) q.val.1
  rw [cof,head,R.stored_eq (List.get_mem ..)]; rfl

theorem once : R.order.Nodup := by
  have sorted := R.symbolic.descending.sublist R.kept
  have nd : R.used.Nodup := sorted.imp (fun h eq => by subst_vars; exact lt_irrefl _ h)
  apply (by simpa using nd : R.used.attach.Nodup).map
  intro p q h
  exact Subtype.ext ((R.decoded p).symm.trans ((congrArg (fun k => (exponentColumns R.pivot k,R.reducer k)) h).trans
    (R.decoded q)))

theorem decoded_order : R.order.map (fun k => (exponentColumns R.pivot k,R.reducer k)) = R.used := by
  rw [order,List.map_map]
  exact (List.map_congr_left (fun q _ => R.decoded q)).trans (List.attach_map_subtype_val _)

/-- One sparse sweep over the polynomial reducers actually visited by the stage. -/
noncomputable def sweepUpdates : List (Reducer K (n+1)) → Poly K (n+1) → ℕ
  | [], _ => 0
  | q :: qs, p => by
    classical
    exact if coeff q.1 p = 0 then sweepUpdates qs p
      else q.2.support.card + sweepUpdates qs (p - coeff q.1 p • q.2)

theorem indexed_updates (p : Poly K (n+1)) :
    sweepUpdates R.used p = updates (exponentColumns R.pivot) R.reducer R.order p := by
  rw [← R.decoded_order]
  generalize R.order = ks
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,sweepUpdates,updates]
    split <;> simp_all

theorem used_mass :
    (R.used.map (fun q => q.2.support.card)).sum ≤ ∑ i, (R.reducer i).support.card := by
  rw [← R.decoded_order,List.map_map]
  change (R.order.map (fun i => (R.reducer i).support.card)).sum ≤ _
  rw [← List.sum_toFinset _ R.once]
  exact sum_le_sum_of_subset (subset_univ _)

theorem raw_eq {p : PolyPair (n+1) K} (hp : p ∈ selectedRows m R.state d)
    (one : ∀ f ∈ R.state.rows, m.Monic f) :
    R.raw ⟨pairHeads m p,hp.2.2⟩ = halfRow m p.2 (pairLcm m p) := by
  rw [(R.opening.pair_halves R.symbolic one R.distinct hp).2]
  exact congrArg (_ * ·) (R.stored_eq hp.2.1)

noncomputable def rank := (ResidualEchelon.extract m (R.targets.map
  (fun e => sweep R.symbolic.reducers (R.raw e)))).length

noncomputable def measured (ω : ℝ) := matrixPrice ω R.cols.card R.pivots.card
  (R.cols \ R.pivots).card R.rank R.targets.length (R.used.map (fun q => q.2.support.card)).sum
  (R.targets.map (fun e => (R.raw e).support.card)).sum
  (R.targets.map (fun e => sweepUpdates R.used (R.raw e))).sum

noncomputable def maxLength := (range (d+1)).sup fun e =>
  (∑ b ∈ R.degrees e, (n+1).choose b) + (generators J e).card

noncomputable def budget (ω : ℝ) (width z k : ℕ) :=
  let V := (freeLabels J d R.layers).card
  matrixPrice ω width (width-V) V z k (openingMass J d R.degrees R.layers (squareCap J d))
    (k * R.maxLength) (topUpdates J d k (halfWeight J d R.degrees R.layers))

/-- Learning may charge the full supply of class slots. A replay profile
uses at most one slot per retained index and has exactly its echelon rank. -/
theorem learning_count (hJ : SquareStaircase J) :
    R.targets.length ≤ (candidateSlots J d).card := batch_size_le R.opening hJ _ R.unique

theorem profile_count {α : Type*} (row : α → Poly K (n+1)) (xs : List α) :
    (profile m row xs).1.length = (ResidualEchelon.extract m (xs.map row)).length := by
  obtain ⟨_,len,_,out⟩ := profile_spec (m := m) row xs
  exact len.trans (congrArg List.length out)

theorem rank_le_count : R.rank ≤ R.targets.length := by
  let row := fun e => sweep R.symbolic.reducers (R.raw e)
  exact (profile_count (m := m) row R.targets).symm.le.trans
    (profile_spec (m := m) row R.targets).1.length_le

theorem price_le (hJ : SquareStaircase J) {κ} (est : RowEstimates J κ) (hd : 3 ≤ d)
    {ω : ℝ} (lo : 2 ≤ ω) (hi : ω ≤ 3) (envelope : Finset (Mono (n+1)))
    (inside : R.cols ⊆ envelope) (reserve : freeLabels J d R.layers ⊆ envelope)
    {z k : ℕ} (rank : R.rank ≤ z) (count : R.targets.length ≤ k) :
    R.measured ω ≤ R.budget ω envelope.card z k := by
  classical
  have terms (g) (hg : g ∈ R.heads) : ∀ t ∈ (R.stored g).support, RowTerm J g t := by
    obtain ⟨hf,eq⟩ := rowAt_spec hg
    intro t ht
    have row := R.terms _ hf t ht
    rwa [eq] at row
  have allowed (g) (hg : g ∈ R.heads) : ∀ t ∈ (R.stored g).support,
      Mono.deg (t : Mono (n+1)) ∈ R.degrees g.deg := by
    obtain ⟨hf,eq⟩ := rowAt_spec hg
    intro t ht
    have fit := R.allowed _ hf t ht
    rwa [eq] at fit
  have label (c) (hc : c ∈ R.cols) : AffinePath J d c ∧ c.deg ∈ R.layers := by
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hc
    exact ⟨R.opening.column_paths R.symbolic R.terms t ht,R.layer t ht⟩
  obtain ⟨mass,updates⟩ := selected_sparse_budget R.opening hJ est hd R.stored terms
    R.degrees allowed R.cols (fun c hc => (label c hc).1) R.layers (fun c hc => (label c hc).2)
    R.targets R.unique R.order R.once
  obtain ⟨width,pivots,residual⟩ := R.opening.dimensions hJ _ envelope R.layers inside reserve
    (fun c hc => ⟨(label c hc).2,(path_envelope hJ est hd (label c hc).1).2.1⟩)
  have length (e : ↥(selectedEdges R.state d)) : (R.raw e).support.card ≤ R.maxLength := by
    have hg := R.opening.right_mem _ e.property
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hg
    have low := R.opening.older _ hg
    exact (target_length hJ (eq ▸ R.opening.ordered.minimal i) _ _ (terms _ hg) _ (allowed _ hg)).trans
      (Finset.le_sup (f := fun j => (∑ b ∈ R.degrees j, (n+1).choose b) + (generators J j).card)
        (mem_range.mpr (Nat.lt_succ_of_lt low)))
  have totalLength (xs : List ↥(selectedEdges R.state d)) :
      (xs.map (fun e => (R.raw e).support.card)).sum ≤ xs.length * R.maxLength := by
    induction xs with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add (length e) ih).trans_eq (Nat.add_comm ..)
  unfold measured
  simp_rw [R.indexed_updates]
  apply matrixPrice_mono lo hi width pivots residual rank count (R.used_mass.trans mass)
    ((totalLength _).trans (Nat.mul_le_mul_right _ count))
  apply updates.trans
  obtain ⟨tail,eq⟩ := List.take_prefix_take_left (l := (((candidateSlots J d).toList.map
    (fun s => halfWeight J d R.degrees R.layers s.2.1 s.1)).mergeSort (· ≥ ·))) count
  unfold topUpdates
  rw [← eq,List.sum_append]
  omega

end CostedRound

/-- The homogeneous matrix contains terms of its own degree. The affine
replay also includes lower degrees. -/
def stageLayers (replay : Bool) (e : ℕ) : Finset ℕ := if replay then range (e+1) else {e}

noncomputable def stageRowCap (J : Set (Mono (n+1))) (replay : Bool) (d : ℕ) :=
  if replay then (generators J d).card else (candidateSlots J d).card

noncomputable def squareDegreePrice (J : Set (Mono (n+1))) (replay : Bool) (d : ℕ) (ω : ℝ) :=
  let layers := stageLayers replay d
  let C := prefixWidth J d layers
  let V := (freeLabels J d layers).card
  let k := stageRowCap J replay d
  let L := (range (d+1)).sup fun e => (∑ b ∈ stageLayers replay e, (n+1).choose b) + (generators J e).card
  matrixPrice ω C (C-V) V (generators J d).card k
    (openingMass J d (stageLayers replay) layers (squareCap J d)) (k*L)
    (topUpdates J d k (halfWeight J d (stageLayers replay) layers))

/-- Stage-specific data supplied by the Schur echelon and its retained
profile. The column, reducer, row-length and update budgets are derived. -/
structure StageCharge (m : MonomialOrder (Fin (n+1))) (K : Type*) [Field K]
    (J : Set (Mono (n+1))) (replay : Bool) (d : ℕ) where
  round : CostedRound m K J d
  degrees : round.degrees = stageLayers replay
  layers : round.layers = stageLayers replay d
  profile : if replay then round.targets.length ≤ (generators J d).card
    else round.rank ≤ (generators J d).card

noncomputable def stageMeasured {replay : Bool} (ω : ℝ) (s : Option (StageCharge m K J replay d)) :=
  s.elim 0 (fun b => b.round.measured ω)

theorem StageCharge.degree_price_le {replay : Bool} (s : StageCharge m K J replay d)
    (hJ : SquareStaircase J) {κ} (est : RowEstimates J κ) (hd : 3 ≤ d)
    {ω : ℝ} (lo : 2 ≤ ω) (hi : ω ≤ 3) : s.round.measured ω ≤ squareDegreePrice J replay d ω := by
  let R := s.round
  let E := prefixEnvelope J d R.layers
  have inside : R.cols ⊆ E := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hu
    exact path_mem_prefix hJ est hd (R.opening.column_paths R.symbolic R.terms t ht) (R.layer t ht)
  have top : d ∈ R.layers := by change d ∈ s.round.layers; rw [s.layers]; cases replay <;> simp [stageLayers]
  have bounded (b) (hb : b ∈ R.layers) : b ≤ d := by
    change b ∈ s.round.layers at hb
    rw [s.layers] at hb
    cases replay with
    | false => exact (mem_singleton.mp hb).le
    | true => exact Nat.le_of_lt_succ (mem_range.mp hb)
  have rankCount : R.rank ≤ (generators J d).card ∧ R.targets.length ≤ stageRowCap J replay d := by
    have prof := s.profile
    cases replay with
    | false => exact ⟨prof,R.learning_count hJ⟩
    | true => exact ⟨R.rank_le_count.trans prof,prof⟩
  apply (R.price_le hJ est hd lo hi E inside (freeLabels_subset_prefix hJ _ top bounded)
    rankCount.1 rankCount.2).trans
  change R.budget ω E.card _ _ ≤ _
  have width := prefixEnvelope_card_le J d R.layers
  have compare : R.budget ω E.card (generators J d).card (stageRowCap J replay d) ≤
      R.budget ω (prefixWidth J d R.layers) (generators J d).card (stageRowCap J replay d) :=
    matrixPrice_mono lo hi width (Nat.sub_le_sub_right width _) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  simpa only [R,CostedRound.budget,CostedRound.maxLength,s.degrees,s.layers,squareDegreePrice] using compare

theorem square_stages_price_le (hJ : SquareStaircase J) {κ} (est : RowEstimates J κ)
    {ω : ℝ} (lo : 2 ≤ ω) (hi : ω ≤ 3)
    (learn : (d : ℕ) → Option (StageCharge m K J false d))
    (replay : (d : ℕ) → Option (StageCharge m K J true d)) :
    squareTotal ω (n+1) (fun d => stageMeasured ω (learn d)) (fun d => stageMeasured ω (replay d)) ≤
      squareTotal ω (n+1) (fun d => squareDegreePrice J false d ω) (fun d => squareDegreePrice J true d ω) := by
  have one {replay d} (s : Option (StageCharge m K J replay d)) (hd : 3 ≤ d) :
      stageMeasured ω s ≤ squareDegreePrice J replay d ω := by
    cases s with
    | none => exact matrixPrice_nonneg _ _ _ _ _ _ _ _ _
    | some s => exact s.degree_price_le hJ est hd lo hi
  exact squareTotal_mono _ _ (fun d hd _ => one (learn d) hd) (fun d hd _ => one (replay d) hd)

end F4Support.AffineReturns.SquareReplay
