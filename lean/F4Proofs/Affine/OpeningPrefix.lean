import F4Proofs.Affine.OpeningSelection

namespace F4Support.AffineReturns
open Finset MvPolynomial DegreeCompletion Pairs OpeningMatrix
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ}

private theorem insert_congr {j k : ℕ} {f : Fin j → Mono r} {g : Fin k → Mono r}
    (eq : List.ofFn f = List.ofFn g) (v : Mono r) (Q : Finset (Edge r)) :
    insertQueue f v Q = insertQueue g v Q := by
  have size : j = k := by simpa using congrArg List.length eq
  subst k; rw [List.ofFn_inj.mp eq]

private theorem layer_lift (old todo : List (Mono r)) (Q : Finset (Edge r)) :
    insertLayer (old.map freeHead) (Q.image liftPair) (todo.map freeHead) =
      (insertLayer old Q todo).image liftPair := by
  induction todo generalizing old Q with
  | nil => rfl
  | cons v rest ih =>
    have same : List.ofFn (old.map freeHead).get = List.ofFn (fun j => freeHead (old.get j)) := by
      change List.ofFn (old.map freeHead).get = List.ofFn (freeHead ∘ old.get)
      rw [List.ofFn_get,← List.map_ofFn,List.ofFn_get]
    simp only [List.map_cons,insertLayer,insert_congr same,insertQueue_lift]
    simpa only [List.map_append,List.map_cons,List.map_nil] using ih (old ++ [v]) (insertQueue old.get v Q)

private theorem unlift (Q : Finset (Edge r)) : (Q.image liftPair).image projectEdge = Q := by
  rw [image_image]
  apply Eq.trans _ image_id
  apply image_congr
  intro q _
  exact Prod.ext (funext fun i => liftColumn_cast ..) (funext fun i => liftColumn_cast ..)

private theorem heads_lift {m : MonomialOrder (Fin (r+1))} {a : MonomialOrder (Fin r)}
    (L : List (Poly K (r+1))) (head : ∀ g ∈ L, a.degree (setLastOne g) = dropExp (m.degree g))
    (free : ∀ g ∈ L, m.degree g (Fin.last r) = 0) :
    headsOf m L = (headsOf a (L.map setLastOne)).map freeHead := by
  simp only [headsOf,List.map_map]
  apply List.map_congr_left
  intro g hg
  change (m.degree g : Mono (r+1)) = freeHead (a.degree (setLastOne g))
  rw [head g hg]; exact (lift_project (free g hg)).symm

private theorem matrix_congr {j k : ℕ} {f : Fin j → Poly K r} {g : Fin k → Poly K r}
    (eq : List.ofFn f = List.ofFn g) (a : MonomialOrder (Fin r)) (seed : Set (Poly K r)) :
    matrixRows a f seed = matrixRows a g seed := by
  have size : j = k := by simpa using congrArg List.length eq
  subst k; rw [List.ofFn_inj.mp eq]

/-- An affine echelon matrix together with its selected degree. The computed
seeds and ordered reducers fix the polynomial row space of the matrix. -/
structure AffineEchelon (a : MonomialOrder (Fin r)) (s : RoundState r K) (d : ℕ) where
  out : List (Poly K r)
  minimum : ∀ q ∈ s.queue, d ≤ (mlcm q.1 q.2).deg
  live : (selectedEdges s d).Nonempty
  monic : ∀ g ∈ out, a.Monic g
  distinct : (headsOf a out).Nodup
  spanRows : Submodule.span K (Set.range out.get) =
    Submodule.span K (matrixRows a s.rows.get (pairSeeds a (selectedRows a s d)))

namespace AffineEchelon
variable {a : MonomialOrder (Fin r)} {s : RoundState r K} {d : ℕ} (E : AffineEchelon a s d)

noncomputable def newRows := E.out.filter fun p => decide (¬ ∃ g ∈ s.rows, a.degree g ≤ a.degree p)

noncomputable def next : RoundState r K :=
  ⟨s.rows ++ E.newRows,insertLayer (headsOf a s.rows) (s.queue \ selectedEdges s d) (headsOf a E.newRows),
    s.processed ∪ selectedRows a s d⟩

end AffineEchelon

/-- Affine batches before the opening, starting at the input echelon.
Every retained pivot has the selected degree along this prefix. -/
inductive AffinePrefix (a : MonomialOrder (Fin r)) (L : List (Poly K r)) : RoundState r K → Prop where
  | start : AffinePrefix a L (initialState a L)
  | step {s d} : AffinePrefix a L s → (E : AffineEchelon a s d) →
      (∀ g ∈ E.newRows, g.totalDegree = d) → AffinePrefix a L E.next

namespace RoundProjection.Compatible
variable {m : MonomialOrder (Fin (r+1))} {a : MonomialOrder (Fin r)} {s : RoundState (r+1) K}
variable (P : RoundProjection.Compatible m a s)
include P

theorem pending (d : ℕ) : ((s.queue \ selectedEdges s d).image projectEdge) =
    (projectState s).queue \ selectedEdges (projectState s) d := by
  rw [P.selected_edges]
  apply image_sdiff_of_injOn _ (filter_subset ..)
  intro p hp q hq eq
  obtain ⟨pl,pr⟩ := P.queue_free hp
  obtain ⟨ql,qr⟩ := P.queue_free hq
  exact (lift_edge pl pr).symm.trans ((congrArg liftPair eq).trans (lift_edge ql qr))

private theorem output_head {d} (B : MatrixRound m s d)
    (orders : ∀ u v : Exp (r+1), u.degree = v.degree →
      (m.toSyn u < m.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v)))
    {g} (hg : g ∈ B.out) : a.degree (setLastOne g) = dropExp (m.degree g) ∧ a.Monic (setLastOne g) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
  exact specialize_monic_head orders (B.output_mem P.homogeneous i).1 (B.monic i)

noncomputable def echelon {d} (B : MatrixRound m s d)
    (orders : ∀ u v : Exp (r+1), u.degree = v.degree →
      (m.toSyn u < m.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v)))
    (minimum : ∀ q ∈ s.queue, d ≤ (mlcm q.1 q.2).deg) (live : (selectedEdges s d).Nonempty) :
    AffineEchelon a (projectState s) d := by
  refine ⟨B.out.map setLastOne,?_,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    obtain ⟨l,h⟩ := P.queue_free hw
    exact (minimum w hw).trans_eq (lcm_project l h)
  · rw [P.selected_edges]; exact live.image _
  · rintro _ hg
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp hg
    exact (P.output_head B orders mem).2
  · rw [headsOf,List.map_map]
    have proj : B.out.map (fun g => (a.degree (setLastOne g) : Mono r)) = (headsOf m B.out).map project := by
      rw [headsOf,List.map_map]
      apply List.map_congr_left
      intro g hg
      exact congrArg (fun u : Exp r => (u : Mono r)) (P.output_head B orders hg).1
    rw [show ((fun f : Poly K r => (a.degree f : Mono r)) ∘ setLastOne) =
        (fun g : Poly K (r+1) => (a.degree (setLastOne g) : Mono r)) from rfl,proj]
    apply B.output_heads_nodup.map_on
    intro u hu v hv eq
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hh
    have x : dropExp (m.degree (B.out.get i)) = dropExp (m.degree (B.out.get j)) := Finsupp.ext (congrFun eq)
    exact congrArg (fun u : Exp (r+1) => (u : Mono (r+1))) (by
      rw [← lift_dropExp (B.degree i),x,lift_dropExp (B.degree j)])
  · have fam : List.ofFn (projectState s).rows.get = List.ofFn (fun i => setLastOne (s.rows.get i)) := by
      change List.ofFn (projectState s).rows.get = List.ofFn (setLastOne ∘ s.rows.get)
      rw [List.ofFn_get,← List.map_ofFn,List.ofFn_get]; rfl
    rw [matrix_congr fam]
    have rows : Set.range (B.out.map (setLastOne (K := K))).get = Set.range (fun i => setLastOne (B.out.get i)) := by
      ext g
      rw [Set.mem_range,← List.mem_iff_get,List.mem_map]
      exact ⟨fun ⟨f,hf,eq⟩ => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf; exact ⟨i,eq⟩,
        fun ⟨i,eq⟩ => ⟨_,List.get_mem _ i,eq⟩⟩
    rw [rows]; exact P.echelon_span B

theorem retained {d} (B : MatrixRound m s d) (orders minimum live) :
    (P.echelon B orders minimum live).newRows = B.newRows.map setLastOne := by
  change (B.out.map setLastOne).filter _ = (B.out.filter _).map setLastOne
  rw [List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro f hf
  apply decide_eq_decide.mpr
  apply not_congr
  constructor
  · rintro ⟨g,hg,dvd⟩
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
    rw [P.head _ hh,(P.output_head B orders hf).1] at dvd
    exact ⟨h,hh,(project_divides (P.free h hh)).mpr dvd⟩
  · rintro ⟨g,hg,dvd⟩
    refine ⟨_,List.mem_map.mpr ⟨_,hg,rfl⟩,?_⟩
    rw [P.head _ hg,(P.output_head B orders hf).1]
    exact (project_divides (P.free g hg)).mp dvd

theorem next {d} (B : MatrixRound m s d) (orders minimum live)
    (free : ∀ g ∈ B.newRows, m.degree g (Fin.last r) = 0) :
    (P.echelon B orders minimum live).next = projectState B.next := by
  let E := P.echelon B orders minimum live
  have retained := P.retained B orders minimum live
  have oldHeads := heads_lift s.rows P.head P.free
  have newHeads := heads_lift B.newRows (fun g hg => (P.output_head B orders (List.mem_filter.mp hg).1).1) free
  let rem := s.queue \ selectedEdges s d
  have back : (rem.image projectEdge).image liftPair = rem := by
    rw [image_image]
    apply Eq.trans _ image_id
    apply image_congr
    intro q hq
    obtain ⟨l,h⟩ := P.queue_free (mem_sdiff.mp hq).1
    exact lift_edge l h
  unfold AffineEchelon.next MatrixRound.next projectState
  simp only [List.map_append,Set.image_union]
  congr 1
  · exact congrArg (fun rows => (projectState s).rows ++ rows) retained
  · change insertLayer (headsOf a (projectState s).rows) ((projectState s).queue \ selectedEdges (projectState s) d)
        (headsOf a E.newRows) = (insertLayer (headsOf m s.rows) rem (headsOf m B.newRows)).image projectEdge
    rw [← P.pending,oldHeads,newHeads,show E.newRows = _ from retained,← back,layer_lift,unlift]; rfl
  · exact congrArg (fun t => projectPair '' s.processed ∪ t) (P.selected_pairs d)

end RoundProjection.Compatible

/-- Specialize the entire homogeneous prefix, including its initial pair
queue and each polynomial matrix, while all stored heads are free of z. -/
theorem affine_prefix_of_homogeneous {m : MonomialOrder (Fin (r+1))} {a : MonomialOrder (Fin r)}
    {L : List (Poly K (r+1))} {s : RoundState (r+1) K} (run : MatrixRun m L s)
    (one : ∀ g ∈ L, m.Monic g) (distinct : Set.InjOn m.degree {g | g ∈ L})
    (inputHom : ∀ g ∈ L, g.IsHomogeneous (m.degree g).degree)
    (orders : ∀ u v : Exp (r+1), u.degree = v.degree →
      (m.toSyn u < m.toSyn v ↔ a.toSyn (dropExp u) < a.toSyn (dropExp v)))
    (graded : ∀ p : Poly K r, (a.degree p).degree = p.totalDegree)
    (free : ∀ g ∈ s.rows, m.degree g (Fin.last r) = 0) :
    AffinePrefix a (L.map setLastOne) (projectState s) := by
  induction run with
  | start =>
    have heads := heads_lift L (fun g hg => (specialize_monic_head orders (inputHom g hg) (one g hg)).1) free
    suffices eq : projectState (initialState m L) = initialState a (L.map setLastOne) by
      rw [eq]; exact .start
    unfold projectState initialState
    congr 1
    · rw [heads]
      simpa only [List.map_nil,image_empty,unlift] using congrArg (image projectEdge)
        (layer_lift [] (headsOf a (L.map setLastOne)) ∅)
    · exact Set.image_empty _
  | @step prev d history B minimum live ih =>
    have old (g) (hg : g ∈ prev.rows) := free g (List.mem_append_left _ hg)
    have fresh (g) (hg : g ∈ B.newRows) := free g (List.mem_append_right _ hg)
    have inv := history.invariant distinct one inputHom
    let P : RoundProjection.Compatible m a prev :=
      ⟨old,fun g hg => (specialize_monic_head orders (inv.homogeneous g hg) (inv.monic g hg)).1,
        inv.homogeneous,inv.queue.1⟩
    rw [← P.next B orders minimum live fresh]
    apply AffinePrefix.step (ih old)
    rw [P.retained]
    intro p hp
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
    have out := (List.mem_filter.mp hg).1
    have head := (P.output_head B orders out).1
    have deg : (m.degree g).degree = d := by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp out; exact B.degree i
    rw [← graded,head]
    simpa [fresh g hg,deg] using drop_degree_add_last (m.degree g)

namespace OpeningMatrix
variable {F : Fin (r+1) → Poly K r} {C : ReturnBoundary F} (O : OpeningMatrix C)

theorem affine_prefix (A : ReturnHypotheses F) :
    AffinePrefix O.affine (C.start.map setLastOne) (projectState C.state) := by
  obtain ⟨hom,deg⟩ := quadratic_input_echelon C.H C.quadratic C.start C.one C.inputs
  exact affine_prefix_of_homogeneous C.run C.one C.distinct (fun g hg => deg g hg ▸ hom g hg)
    O.compat O.graded (O.projection A).free

end OpeningMatrix
end F4Support.AffineReturns
