import F4Proofs.Affine.OpeningStorage
import F4Proofs.Affine.ReturnDescent
import F4Proofs.Overdetermined.OverRestriction

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs SquareMQ
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ} {F : Fin (r+1) → Poly K r}

structure OpeningMatrix (C : ReturnBoundary F) where
  enoughVars : 2 ≤ r
  affine : MonomialOrder.{0,0} (Fin r)
  graded : ∀ p : Poly K r, (affine.degree p).degree = p.totalDegree
  homOrder : ∀ u v : Exp (r+1), u.degree = v.degree →
    (C.order.toSyn u < C.order.toSyn v ↔ Mono.dlt u v)
  affOrder : ∀ u v : Exp r, affine.toSyn u < affine.toSyn v ↔
    Mono.deg u < Mono.deg v ∨ (Mono.deg u = Mono.deg v ∧ Mono.dlt u v)
  square : SquareStaircase (homogeneousHeads C.order (Ideal.span (Set.range C.start.get)))
  batch : MatrixRound C.order C.state ((r+1)-(r+1)/2+1)
  selected : (selectedEdges C.state ((r+1)-(r+1)/2+1)).Nonempty
  minimum : ∀ q ∈ C.state.queue, (r+1)-(r+1)/2+1 ≤ (mlcm q.1 q.2).deg

namespace ReturnBoundary
variable (C : ReturnBoundary F)

/-- Restriction of the homogenized leading ideal to the affine variables. -/
def sectionIdeal := Over.restrictIdeal (Nat.le_succ r)
  (homogeneousHeads C.order (Ideal.span (Set.range C.start.get)))

end ReturnBoundary

namespace OpeningMatrix
variable {C : ReturnBoundary F} (O : OpeningMatrix C)

abbrev compat := grevlex_drop_order C.order O.affine O.homOrder O.affOrder
abbrev lastOrder := last_priority_of_grevlex (fun u v h => (O.homOrder u v h).mpr)

noncomputable def ordinary := C.state.rows.map setLastOne ++
  (O.batch.newRows.filter (fun g => decide (C.order.degree g (Fin.last r) = 0))).map setLastOne

noncomputable abbrev active := openingRows ((r+1)-(r+1)/2) O.batch.newRows

theorem ordinary_spec (A : ReturnHypotheses F) (p) (hp : p ∈ O.ordinary) :
    O.affine.Monic p ∧ p ∈ certificates F (O.affine.degree p).degree := by
  rcases List.mem_append.mp hp with previous | added
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp previous
    obtain ⟨one,_,cert⟩ := C.ordinary_prefix A O.enoughVars O.affine O.compat O.lastOrder O.selected g hg
    exact ⟨one,cert⟩
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp added
    obtain ⟨newRow,free⟩ := List.mem_filter.mp hg
    obtain ⟨one,_,sum,cert⟩ := C.opening_row O.affine O.compat O.graded O.batch newRow
    rw [of_decide_eq_true free,add_zero] at sum
    rw [O.graded,sum]
    exact ⟨one,cert⟩

include O in
theorem high_mem {u : Mono r} (high : (r+1)/2 < u.deg) : u ∈ C.sectionIdeal := by
  by_contra outside
  have h := standard_last_power O.square outside
  change 2*(Over.extend (Nat.le_succ r) u).deg-(r+1) ≤ Over.extend (Nat.le_succ r) u (Fin.last r) at h
  rw [Over.extend_deg,Over.extend_level (Nat.le_succ r) u (Fin.last r) le_rfl] at h
  omega

/-- Degree completion supplies an ordinary stored divisor for each affine
ideal column through the opening degree. Its homogeneous head is free of z
because it divides a z-free column. -/
theorem ordinary_cover (A : ReturnHypotheses F) {u : Mono r} (mem : u ∈ C.sectionIdeal)
    (small : u.deg ≤ (r+1)-(r+1)/2+1) :
    ∃ p ∈ O.ordinary, (O.affine.degree p : Mono r) ≤ u := by
  let v := Over.extend (Nat.le_succ r) u
  obtain ⟨f,fi,fh,nz,head⟩ := mem
  have deg : v.deg = u.deg := Over.extend_deg _ _
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have hom (g) (hg : g ∈ C.start) := hd g hg ▸ hh g hg
  have cover : ∃ g ∈ O.batch.next.rows, C.order.degree g ≤ C.order.degree f := by
    by_cases top : u.deg = (r+1)-(r+1)/2+1
    · exact C.run.complete_selected_degree O.batch C.distinct C.one hom O.selected O.minimum
        ((deg.trans top) ▸ fh) nz fi
    · obtain ⟨g,hg,dvd⟩ := C.run.complete_skipped_degree C.distinct C.one hom
        (fun q hq => (lt_of_le_of_ne small top).trans_le (O.minimum q hq)) (deg ▸ fh) nz fi
      exact ⟨g,List.mem_append_left _ hg,dvd⟩
  obtain ⟨g,hg,dvd⟩ := cover
  have le : (C.order.degree g : Mono (r+1)) ≤ v := by
    change (C.order.degree f : Mono (r+1)) = v at head
    rw [← head]; exact dvd
  have free := Nat.eq_zero_of_le_zero ((le (Fin.last r)).trans_eq
    (Over.extend_level (Nat.le_succ r) u (Fin.last r) le_rfl))
  have proj : (dropExp (C.order.degree g) : Mono r) ≤ u := fun i => by
    change C.order.degree g i.castSucc ≤ u i
    simpa [v,Over.extend,i.isLt] using le i.castSucc
  rcases List.mem_append.mp hg with prev | newRow
  · obtain ⟨_,h,_⟩ := C.ordinary_prefix A O.enoughVars O.affine O.compat O.lastOrder O.selected g prev
    exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨g,prev,rfl⟩),h.symm ▸ proj⟩
  · obtain ⟨_,h,_⟩ := C.opening_row O.affine O.compat O.graded O.batch newRow
    exact ⟨_,List.mem_append_right _ (List.mem_map.mpr
      ⟨g,List.mem_filter.mpr ⟨newRow,decide_eq_true free⟩,rfl⟩),h.symm ▸ proj⟩

private theorem minimal_cover (A : ReturnHypotheses F) {u : Mono r} (hu : SquareMQ.Minimal C.sectionIdeal u) :
    ∃ p ∈ O.ordinary, (O.affine.degree p : Mono r) ≤ u := by
  apply O.ordinary_cover A hu.1
  by_contra! large
  let v := u.trunc ((r+1)/2+1)
  have deg : v.deg = (r+1)/2+1 := by simp [v,min_eq_right (by omega : (r+1)/2+1 ≤ u.deg)]
  have eq := hu.2 v (O.high_mem (by omega)) (Mono.trunc_le _ _)
  have := congrArg Mono.deg eq
  omega

/-- Reflection gives an actual emitting row at every central standard
column, with the correct projected pivot. -/
theorem standard_hit {u : Mono r} (deg : u.deg = (r+1)/2) (outside : u ∉ C.sectionIdeal) :
    ∃ p ∈ O.active, (O.affine.degree p : Mono r) = u := by
  let D := (r+1)/2
  let gap := r+1-2*D
  let v := Over.extend (Nat.le_succ r) u
  let h := lastString (Fin.last r) v (gap+1)
  have center : 2*D+gap = r+1 := by dsimp [gap,D]; omega
  have shape : D+gap+1 = (r+1)-(r+1)/2+1 := by dsimp [gap,D]; omega
  have standard : v ∈ prefixSlice (homogeneousHeads C.order (Ideal.span (Set.range C.start.get))) r D :=
    mem_prefixSlice.mpr ⟨(Over.extend_deg _ _).trans deg,outside,Over.extend_level _ _⟩
  have last : h (Fin.last r) = gap+1 := by
    simp [h,string_apply,v,Over.extend_level (Nat.le_succ r) u (Fin.last r) le_rfl]
  have degree : h.deg = (r+1)-(r+1)/2+1 := by
    rw [← shape,string_degree,Over.extend_deg,deg]; dsimp [D]; omega
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have minimal := ((reflected_affine_heads O.square (by have := O.enoughVars; dsimp [D]; omega : 0 < D)
    center h).mpr ⟨v,standard,rfl⟩).1
  have fresh : h ∉ headsOf C.order C.state.rows := by
    rintro mem
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp mem
    have bound : (C.order.degree g).degree < (r+1)-(r+1)/2+1 := by
      rcases C.run.older_degrees g hg with input | earlier
      · rw [hd g input]; have := O.enoughVars; omega
      · obtain ⟨q,hq⟩ := O.selected
        exact (mem_filter.mp hq).2 ▸ earlier q (mem_filter.mp hq).1
    exact bound.ne ((exp_degree _).symm.trans ((congrArg Mono.deg eq).trans degree))
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp ((C.run.new_minimal O.batch C.distinct C.one
    (fun p hp => hd p hp ▸ hh p hp) O.selected O.minimum degree).mpr ⟨minimal,fresh⟩)
  obtain ⟨_,head,sum,_⟩ := C.opening_row O.affine O.compat O.graded O.batch hg
  have pow := (congrFun eq (Fin.last r)).trans last
  refine ⟨setLastOne g,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,hg,rfl⟩,decide_eq_true (by omega)⟩,?_⟩
  rw [head]
  funext i
  have p := congrFun eq i.castSucc
  change C.order.degree g i.castSucc = u i
  simpa [h,v,string_apply,Over.extend,i.isLt] using p

include O in
theorem section_hilbert (d : ℕ) : (standardSlice C.sectionIdeal d).card = layer (r+1) d := by
  rw [ReturnBoundary.sectionIdeal,Over.restrict_card,prefixHilbert_computed O.square 1 r rfl]
  cases d <;> rfl

theorem ordinary_in_section (A : ReturnHypotheses F) {p : Poly K r} (hp : p ∈ O.ordinary) :
    (O.affine.degree p : Mono r) ∈ C.sectionIdeal := by
  obtain ⟨hh,hd⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have inv := C.run.invariant C.distinct C.one (fun g hg => hd g hg ▸ hh g hg)
  have lift {g : Poly K (r+1)} {u : Exp r} (eq : u = dropExp (C.order.degree g))
      (free : C.order.degree g (Fin.last r) = 0)
      (mem : (C.order.degree g : Mono (r+1)) ∈ homogeneousHeads C.order (Ideal.span (Set.range C.start.get))) :
      (u : Mono r) ∈ C.sectionIdeal := by
    change Over.extend (Nat.le_succ r) u ∈ homogeneousHeads C.order (Ideal.span (Set.range C.start.get))
    have same : Over.extend (Nat.le_succ r) u = (C.order.degree g : Mono (r+1)) := by
      rw [eq]
      apply Over.extend_of_level
      intro i hi
      have eq : i = Fin.last r := Fin.ext (by simp; omega)
      subst i
      exact free
    exact same.symm ▸ mem
  rcases List.mem_append.mp hp with prev | newRow
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp prev
    apply lift (C.ordinary_prefix A O.enoughVars O.affine O.compat O.lastOrder O.selected g hg).2.1
    · apply prefall_free_heads A O.enoughVars C.H C.quadratic C.specialize C.run C.one C.distinct
        C.inputs O.lastOrder g hg
      rcases C.run.older_degrees g hg with input | earlier
      · rw [hd g input]; have := O.enoughVars; omega
      · obtain ⟨q,hq⟩ := O.selected
        obtain ⟨mem,deg⟩ := mem_filter.mp hq
        have := earlier q mem
        omega
    · exact ⟨g,inv.ideal ▸ Ideal.subset_span (List.mem_iff_get.mp hg),
        (exp_degree _).symm ▸ inv.homogeneous g hg,(inv.monic g hg).ne_zero,rfl⟩
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp newRow
    obtain ⟨newRow,free⟩ := List.mem_filter.mp hg
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp (List.mem_filter.mp newRow).1
    have dg := (congrArg (fun p : Poly K (r+1) => Mono.deg (C.order.degree p)) eq).symm.trans
      ((exp_degree _).trans (O.batch.degree j))
    exact lift (C.opening_row O.affine O.compat O.graded O.batch newRow).2.1 (of_decide_eq_true free)
      (((C.run.new_minimal O.batch C.distinct C.one (fun p hp => hd p hp ▸ hh p hp) O.selected O.minimum dg).mp
        (List.mem_map.mpr ⟨g,newRow,rfl⟩)).1.1)

theorem active_count (A : ReturnHypotheses F) : O.active.length = layer (r+1) ((r+1)/2) :=
  first_opening_count A O.enoughVars C.H C.quadratic C.specialize C.run C.one C.distinct
    C.inputs O.lastOrder O.batch O.selected O.minimum

theorem opening_standard_heads (A : ReturnHypotheses F) :
    (headsOf O.affine O.active).toFinset = standardSlice C.sectionIdeal ((r+1)/2) := by
  let heads := headsOf O.affine O.active
  let D := (r+1)/2
  have count : heads.length = layer (r+1) D := by
    simpa [heads,headsOf] using O.active_count A
  have incl : standardSlice C.sectionIdeal D ⊆ heads.toFinset := by
    intro u hu
    obtain ⟨deg,out⟩ := Over.standard_mem.mp hu
    obtain ⟨p,hp,eq⟩ := O.standard_hit deg out
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,eq⟩)
  exact (Finset.eq_of_subset_of_card_le incl ((List.toFinset_card_le _).trans_eq
    (count.trans (O.section_hilbert D).symm))).symm

theorem opening_layer (A : ReturnHypotheses F) :
    CompleteLayer ((r+1)/2) (headsOf O.affine O.ordinary) (headsOf O.affine O.active) := by
  let heads := headsOf O.affine O.active
  let D := (r+1)/2
  have count : heads.length = layer (r+1) D := by simpa [heads,headsOf] using O.active_count A
  have sets := (O.opening_standard_heads A).symm
  have nd : heads.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList heads)).mp
    ((congrArg Finset.card sets).symm.trans ((O.section_hilbert D).trans count.symm))
  have std (v) (hv : v ∈ heads) := Over.standard_mem.mp (sets.symm ▸ List.mem_toFinset.mpr hv)
  refine ⟨nd,fun v hv => (std v hv).1,?_,?_⟩
  · intro v hv u hu dvd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    exact (std v hv).2 (O.square.1 _ (O.ordinary_in_section A hp) _ ((Over.extend_le _).mpr dvd))
  · intro v hv i
    have degree : (timesVar v i).deg = (r+1)/2+1 := (deg_add_single v i 1).trans (congrArg (·+1) (std v hv).1)
    obtain ⟨p,hp,dvd⟩ := O.ordinary_cover A (O.high_mem (u := timesVar v i) (by omega)) (by omega)
    exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,dvd⟩

/-- Once the old higher pending pairs are provided, insertion of the opening
drops selects exactly r times the central layer at degree D+1. -/
theorem opening_queue (A : ReturnHypotheses F) (pending : Finset (Edge r))
    (above : ∀ p ∈ pending, (r+1)/2+1 < (mlcm p.1 p.2).deg) :
    let old := headsOf O.affine O.ordinary
    let heads := headsOf O.affine O.active
    let Q := insertLayer old pending heads
    (∀ p ∈ Q, (r+1)/2+1 ≤ (mlcm p.1 p.2).deg) ∧
      (Q.filter fun p => (mlcm p.1 p.2).deg = (r+1)/2+1).card = r * layer (r+1) ((r+1)/2) := by
  intro old heads Q
  let D := (r+1)/2
  have shape := O.opening_layer A
  have count := complete_layer_batch old heads pending D above shape.unique shape.degree shape.fresh shape.covered
  exact ⟨count.1,count.2.trans (by simp [heads,headsOf,first_opening_count A O.enoughVars C.H C.quadratic
    C.specialize C.run C.one C.distinct C.inputs O.lastOrder O.batch O.selected O.minimum,OpeningMatrix.active])⟩

/-- Initialize the descending Schur construction directly from the monic
rows emitted by the first homogeneous fall, specialized at z = 1. -/
noncomputable def initialStorage (A : ReturnHypotheses F) : FilledStorage C C.sectionIdeal ((r+1)/2) := by
  let D := (r+1)/2
  let n := O.ordinary.length
  let stored : Fin (n + O.active.length) → Poly K r := Fin.addCases O.ordinary.get O.active.get
  have activeSpec {p : Poly K r} (hp : p ∈ O.active) := C.opening_drop_degree O.affine O.compat O.graded O.enoughVars O.square
    O.batch O.selected O.minimum hp
  let B : ReturnTable K r (n + O.active.length) D := {
    order := O.affine, stored := stored, active := O.active,
    graded := fun _ => (O.graded _).ge,
    monic := Fin.addCases (fun i => by simpa [stored] using (O.ordinary_spec A _ (List.get_mem O.ordinary i)).1)
      (fun j => by simpa [stored] using (activeSpec (List.get_mem O.active j)).1)
    activeFit := fun _ hp => (activeSpec hp).2.1.le }
  have past (i : Fin n) : B.head (i.castAdd O.active.length) = (O.affine.degree (O.ordinary.get i) : Mono r) := by
    simp [B,ReturnTable.head,stored]
  have added (j : Fin O.active.length) : B.head (j.natAdd n) = (O.affine.degree (O.active.get j) : Mono r) := by
    simp [B,ReturnTable.head,stored]
  let cost : Fin (n + O.active.length) → ℕ := Fin.addCases
    (fun i : Fin n => (O.affine.degree (O.ordinary.get i)).degree) (fun _ => r+1-D+1)
  have oldHit {u : Mono r} (hit : ∃ p ∈ O.ordinary, (O.affine.degree p : Mono r) ≤ u) :
      ∃ i : Fin (n+O.active.length), i.val < n ∧ B.head i ≤ u := by
    obtain ⟨p,hp,h⟩ := hit
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i.castAdd _,i.isLt,(past i).symm ▸ h⟩
  refine {
    size := n+O.active.length, table := B, graded := O.graded, oldEnd := n, layerStart := n,
    suffixRows := ⟨O.ordinary,rfl,by simpa using ofFn_append_rows O.ordinary.get O.active⟩,
    bounds := ⟨le_rfl,Nat.le_add_right ..⟩, cost := cost, cert := ?_, ordinary := ?_,
    previous := fun _ lo hi => (hi.not_ge lo).elim, current := ?_, kept := ?_, minimal := ?_,
    upper := ?_, filled := ?_, fit := openingRows_fit _ _, kernel := ?_ }
  · apply Fin.addCases
    · intro i
      simpa [B,stored,cost] using (O.ordinary_spec A _ (List.get_mem O.ordinary i)).2
    · intro j
      simpa [B,stored,cost,D] using (activeSpec (List.get_mem O.active j)).2.2
  · apply Fin.addCases
    · intro i _
      simp only [cost,Fin.addCases_left,past,exp_degree,le_refl]
    · intro j h
      simp at h
  · apply Fin.addCases
    · intro i h
      exact (i.isLt.not_ge h).elim
    · intro j _
      rw [added,exp_degree,O.graded]
      exact ⟨(activeSpec (List.get_mem O.active j)).2.1,by simp only [cost,Fin.addCases_right,D,le_refl]⟩
  · intro g hg
    have prev := C.ordinary_prefix A O.enoughVars O.affine O.compat O.lastOrder O.selected g hg
    obtain ⟨i,_,dvd⟩ := oldHit ⟨setLastOne g,List.mem_append_left _ (List.mem_map.mpr ⟨g,hg,rfl⟩),
      fun l => (DFunLike.congr_fun prev.2.1 l).le⟩
    exact ⟨i,dvd⟩
  · intro u hu
    obtain ⟨i,_,dvd⟩ := oldHit (O.minimal_cover A hu)
    exact ⟨i,dvd⟩
  · intro u hu
    apply oldHit (O.ordinary_cover A (O.high_mem (by omega)) (by omega))
  · intro u hu
    by_cases h : u ∈ C.sectionIdeal
    · obtain ⟨i,_,dvd⟩ := oldHit (O.ordinary_cover A h (by omega))
      exact ⟨i,dvd⟩
    · obtain ⟨p,hp,head⟩ := O.standard_hit hu h
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨j.natAdd _,((added j).trans head).le⟩
  · exact first_opening_kernel A O.enoughVars C.H C.quadratic C.specialize C.run C.one C.distinct
      C.inputs O.lastOrder O.batch O.selected O.minimum

/-- Starting at the first homogeneous fall, every polynomial Schur return
has the stated rank and minimum certificate degree down to the unit. -/
theorem returns_from_opening (A : ReturnHypotheses F) :
    let D := (r+1)/2
    let batches := FilledStorage.descend A D (O.initialStorage A) (by dsimp [D]; omega)
      (fun d _ => O.section_hilbert d)
    List.Forall₂ (fun b (rows : List (Poly K r)) =>
      rows.length = layer (r+1) b ∧ (b = 0 → rows = [1]) ∧
      ∀ p ∈ Submodule.span K (Set.range rows.get), p ≠ 0 →
        p.totalDegree = b ∧ ∀ d, p ∈ certificates F d ↔ r+1-b+1 ≤ d)
      (List.range D).reverse batches :=
  FilledStorage.descend_spec A _ _ _ _

end OpeningMatrix
end F4Support.AffineReturns
