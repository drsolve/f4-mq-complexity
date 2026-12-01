import F4Proofs.Affine.OpeningMatrixRows

namespace F4Support.AffineReturns
open Finset MvPolynomial DegreeCompletion Pairs OpeningMatrix
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ}

def projectEdge (p : Edge (r+1)) : Edge r := (project p.1,project p.2)

noncomputable def projectPair (p : PolyPair (r+1) K) : PolyPair r K := (setLastOne p.1,setLastOne p.2)

noncomputable def projectState (s : RoundState (r+1) K) : RoundState r K where
  rows := s.rows.map setLastOne
  queue := s.queue.image projectEdge
  processed := projectPair '' s.processed

theorem lift_edge {q : Edge (r+1)} (l : q.1 (Fin.last r) = 0) (h : q.2 (Fin.last r) = 0) :
    liftPair (projectEdge q) = q := Prod.ext (lift_project l) (lift_project h)

theorem lcm_project {q : Edge (r+1)} (l : q.1 (Fin.last r) = 0) (h : q.2 (Fin.last r) = 0) :
    (mlcm q.1 q.2).deg = (mlcm (projectEdge q).1 (projectEdge q).2).deg := by
  conv_lhs => rw [← lift_edge l h]
  simp [liftPair]

namespace RoundProjection
variable {s : RoundState (r+1) K} {m : MonomialOrder (Fin (r+1))} {a : MonomialOrder (Fin r)}

structure Compatible (m : MonomialOrder (Fin (r+1))) (a : MonomialOrder (Fin r)) (s : RoundState (r+1) K) : Prop where
  free : ∀ g ∈ s.rows, m.degree g (Fin.last r) = 0
  head : ∀ g ∈ s.rows, a.degree (setLastOne g) = dropExp (m.degree g)
  homogeneous : ∀ g ∈ s.rows, g.IsHomogeneous (m.degree g).degree
  endpoints : ∀ q ∈ s.queue, q.1 ∈ headsOf m s.rows ∧ q.2 ∈ headsOf m s.rows

namespace Compatible
variable (P : Compatible m a s)
include P

theorem queue_free {q} (hq : q ∈ s.queue) : q.1 (Fin.last r) = 0 ∧ q.2 (Fin.last r) = 0 := by
  obtain ⟨l,h⟩ := P.endpoints _ hq
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp l
  obtain ⟨g,hg,eq'⟩ := List.mem_map.mp h
  exact ⟨eq ▸ P.free f hf,eq' ▸ P.free g hg⟩

theorem selected_edges (d : ℕ) :
    selectedEdges (projectState s) d = (selectedEdges s d).image projectEdge := by
  ext p
  constructor
  · intro hp
    obtain ⟨hit,deg⟩ := mem_filter.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hit
    obtain ⟨l,h⟩ := P.queue_free hq
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,(lcm_project l h).trans deg⟩,rfl⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hit,deg⟩ := mem_filter.mp hq
    obtain ⟨l,h⟩ := P.queue_free hit
    exact mem_filter.mpr ⟨mem_image_of_mem _ hit,(lcm_project l h).symm.trans deg⟩

private theorem pair_head {p : PolyPair (r+1) K} (hf : p.1 ∈ s.rows) (hg : p.2 ∈ s.rows) :
    pairHeads a (projectPair p) = projectEdge (pairHeads m p) := by
  apply Prod.ext <;> change (a.degree (setLastOne _) : Mono r) = _
  · rw [P.head _ hf]; rfl
  · rw [P.head _ hg]; rfl

theorem selected_pairs (d : ℕ) : selectedRows a (projectState s) d = projectPair '' selectedRows m s d := by
  ext p
  constructor
  · rintro ⟨hf,hg,hit⟩
    obtain ⟨f,hf,ef⟩ := List.mem_map.mp hf
    obtain ⟨g,hg,eg⟩ := List.mem_map.mp hg
    let q : PolyPair (r+1) K := (f,g)
    have ep : projectPair q = p := Prod.ext ef eg
    rw [← ep,P.pair_head hf hg,P.selected_edges] at hit
    obtain ⟨w,hw,eq⟩ := mem_image.mp hit
    obtain ⟨l,h⟩ := P.queue_free (mem_filter.mp hw).1
    have he : w = pairHeads m q := (lift_edge l h).symm.trans
      ((congrArg liftPair eq).trans (lift_edge (P.free f hf) (P.free g hg)))
    exact ⟨q,⟨hf,hg,he ▸ hw⟩,ep⟩
  · rintro ⟨q,⟨hf,hg,hit⟩,rfl⟩
    refine ⟨List.mem_map.mpr ⟨_,hf,rfl⟩,List.mem_map.mpr ⟨_,hg,rfl⟩,?_⟩
    rw [P.pair_head hf hg,P.selected_edges]
    exact mem_image_of_mem _ hit

private theorem lcm_drop {p : PolyPair (r+1) K} (hf : p.1 ∈ s.rows) (hg : p.2 ∈ s.rows) :
    pairLcm a (projectPair p) = dropExp (pairLcm m p) := by
  change a.degree (setLastOne p.1) ⊔ a.degree (setLastOne p.2) = _
  rw [P.head _ hf,P.head _ hg]; ext i; rfl

theorem seeds (d : ℕ) :
    pairSeeds a (selectedRows a (projectState s) d) = setLastOne '' pairSeeds m (selectedRows m s d) := by
  rw [P.selected_pairs]
  ext f
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,lhs | rhs⟩
    · exact ⟨_,⟨p,hp,Or.inl rfl⟩,(project_half _ (P.head _ hp.1) _).trans (P.lcm_drop hp.1 hp.2.1 ▸ lhs)⟩
    · exact ⟨_,⟨p,hp,Or.inr rfl⟩,(project_half _ (P.head _ hp.2.1) _).trans (P.lcm_drop hp.1 hp.2.1 ▸ rhs)⟩
  · rintro ⟨_,⟨p,hp,lhs | rhs⟩,rfl⟩
    · exact ⟨_,⟨p,hp,rfl⟩,Or.inl (by rw [← lhs,P.lcm_drop hp.1 hp.2.1,project_half _ (P.head _ hp.1)]; rfl)⟩
    · exact ⟨_,⟨p,hp,rfl⟩,Or.inr (by rw [← rhs,P.lcm_drop hp.1 hp.2.1,project_half _ (P.head _ hp.2.1)]; rfl)⟩

theorem matrix (d : ℕ) :
    matrixRows a (fun i => setLastOne (s.rows.get i)) (pairSeeds a (selectedRows a (projectState s) d)) =
      setLastOne '' matrixRows m s.rows.get (pairSeeds m (selectedRows m s d)) := by
  rw [P.seeds]
  symm
  apply specialize_matrix_rows _ _ (fun i => P.homogeneous _ (List.get_mem _ i))
    (fun i => P.head _ (List.get_mem _ i)) (fun i => P.free _ (List.get_mem _ i))
  rintro _ ⟨p,⟨hf,hg,hit⟩,lhs | rhs⟩
  · have deg := (exp_degree (pairLcm m p)).symm.trans (mem_filter.mp hit).2
    exact lhs ▸ deg ▸ homogeneous_half (P.homogeneous _ hf) (le_sup_left : m.degree p.1 ≤ pairLcm m p)
  · have deg := (exp_degree (pairLcm m p)).symm.trans (mem_filter.mp hit).2
    exact rhs ▸ deg ▸ homogeneous_half (P.homogeneous _ hg) (le_sup_right : m.degree p.2 ≤ pairLcm m p)

/-- The specialized echelon output spans the actual affine opening matrix. -/
theorem echelon_span {d} (B : MatrixRound m s d) :
    Submodule.span K (Set.range (fun i => setLastOne (B.out.get i))) =
      Submodule.span K (matrixRows a (fun i => setLastOne (s.rows.get i))
        (pairSeeds a (selectedRows a (projectState s) d))) := by
  rw [P.matrix]
  have all : below (K := K) B.out.get (fun i => B.columns.index (m.degree (B.out.get i))) B.bound =
      Submodule.span K (Set.range B.out.get) := by
    unfold below
    congr 1
    ext f
    exact ⟨fun ⟨i,_,eq⟩ => ⟨i,eq⟩,fun ⟨i,eq⟩ => ⟨i,B.fits i,eq⟩⟩
  have h := congrArg (Submodule.map (setLastOne (r := r) (K := K)).toLinearMap) (all.symm.trans B.spanRows)
  simp only [Submodule.map_span,← Set.range_comp] at h
  exact h

end Compatible
end RoundProjection

namespace OpeningMatrix
variable {F : Fin (r+1) → Poly K r} {C : ReturnBoundary F} (O : OpeningMatrix C)

theorem projection (A : ReturnHypotheses F) : RoundProjection.Compatible C.order O.affine C.state := by
  obtain ⟨hom,deg⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  have inv := C.run.invariant C.distinct C.one (fun g hg => deg g hg ▸ hom g hg)
  exact ⟨fun g hg => O.old_free A _ (List.mem_map.mpr ⟨_,hg,rfl⟩),
    fun g hg => (C.ordinary_prefix A O.enoughVars O.affine O.compat O.lastOrder O.selected g hg).2.1,
    inv.homogeneous,inv.queue.1⟩

end OpeningMatrix
end F4Support.AffineReturns
