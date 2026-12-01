import F4Proofs.Affine.ReturnMatrixRows
import F4Proofs.Affine.ReturnQueue
import F4Proofs.Algorithm.PairOrder

namespace F4Support.AffineReturns
open Finset DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r k e : ℕ}

structure CompleteLayer (e : ℕ) (old heads : List (Mono r)) : Prop where
  unique : heads.Nodup
  degree : ∀ v ∈ heads, v.deg = e
  fresh : ∀ v ∈ heads, ∀ u ∈ old, ¬ u ≤ v
  covered : ∀ v ∈ heads, ∀ i, ∃ u ∈ old, u ≤ timesVar v i

/-- The old prefix and the newly appended rows at a single layer insertion. -/
structure LayerInsertion (B : ReturnTable K r k e) (old : List (Poly K r)) : Prop extends
    CompleteLayer e (headsOf B.order old) (headsOf B.order B.active) where
  stored : List.ofFn B.stored = old ++ B.active
  monic : ∀ j, B.order.Monic (B.active.get j)

namespace ReturnTable
variable (B : ReturnTable K r k e)

/-- Resolve an endpoint in insertion order. Only present endpoints are used
in selected pairs. -/
noncomputable def endpoint (v : Mono r) : Poly K r :=
  ((List.ofFn B.stored).find? (fun p => decide ((B.order.degree p : Mono r) = v))).getD 0

noncomputable def paired (p : Edge r) : PolyPair r K := (B.endpoint p.1,B.endpoint p.2)

noncomputable def scheduledSeeds (edges : Finset (Edge r)) :=
  pairSeeds B.order (B.paired '' (edges : Set (Edge r)))

end ReturnTable

namespace LayerInsertion
variable {B : ReturnTable K r k e} {old : List (Poly K r)} (I : LayerInsertion B old)
include I

private theorem active_lookup (j : Fin B.active.length) :
    B.endpoint (B.order.degree (B.active.get j)) = B.active.get j := by
  let v := (B.order.degree (B.active.get j) : Mono r)
  let test := fun p : Poly K r => decide ((B.order.degree p : Mono r) = v)
  have inj : Function.Injective (fun i : Fin B.active.length => (B.order.degree (B.active.get i) : Mono r)) := by
    apply List.nodup_ofFn.mp
    change (List.ofFn (fun i : Fin B.active.length => (B.order.degree B.active[i.val] : Mono r))).Nodup
    rw [List.ofFn_getElem_eq_map B.active (fun f => (B.order.degree f : Mono r))]
    exact I.unique
  have left : old.find? test = none := by
    apply List.find?_eq_none.mpr
    intro p hp hit
    have eq := of_decide_eq_true hit
    exact I.fresh v (List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩) _ (List.mem_map.mpr ⟨p,hp,rfl⟩) eq.le
  have right : B.active.find? test = some (B.active.get j) := by
    conv_lhs => rw [← List.ofFn_get B.active]
    apply List.find?_ofFn_eq_some.mpr
    exact ⟨decide_eq_true rfl,j,rfl,fun i lt eq => lt.ne (inj (of_decide_eq_true eq))⟩
  change (((List.ofFn B.stored).find? test).getD 0) = _
  rw [I.stored,List.find?_append,left,right]; rfl

theorem prefix_halves {p : Edge r} (created : p ∈ createdPairs (headsOf B.order old) (headsOf B.order B.active))
    (j : Fin B.active.length) (right : (B.order.degree (B.active.get j) : Mono r) = p.2)
    (i : Fin r) (shape : mlcm p.1 p.2 = timesVar p.2 i) :
    let T := pairLcm B.order (B.paired p)
    halfRow B.order (B.endpoint p.1) T ∈ Set.range B.reducers ∧
    halfRow B.order (B.endpoint p.2) T = extraProducts B.active (i,j) := by
  obtain ⟨pre,post,split,mem⟩ := (mem_createdPairs ..).mp created
  let L := headsOf B.order old ++ pre
  obtain ⟨a,ha,edge⟩ := mem_image.mp mem
  have pick : retained L.get p.2 a := (mem_filter.mp ha).2
  have firstHead : L.get a = p.1 := congrArg Prod.fst edge
  have listEq : List.ofFn B.head = headsOf B.order old ++ headsOf B.order B.active := by
    change List.ofFn ((fun g : Poly K r => (B.order.degree g : Mono r)) ∘ B.stored) = _
    rw [← List.map_ofFn,I.stored,List.map_append]; rfl
  have pref : L <+: List.ofFn B.head := ⟨p.2 :: post,by rw [listEq,split,List.append_assoc]⟩
  have le : L.length ≤ k := by simpa using pref.length_le
  let emb := Fin.castLEOrderEmb le
  have before (a : Fin L.length) (l : Fin k) (lt : l < emb a) : ∃ x, emb x = l :=
    ⟨⟨l.val,lt_trans (show l.val < a.val from lt) a.isLt⟩,Fin.ext rfl⟩
  have shared : B.head ∘ emb = L.get := by
    funext x
    change B.head ⟨x.val,x.isLt.trans_le le⟩ = L[x.val]
    simpa only [List.getElem_ofFn] using (pref.getElem x.isLt).symm
  have lhs : B.head (emb a) = p.1 := (congrFun shared a).trans firstHead
  have pick' : retained (B.head ∘ emb) (B.order.degree (B.active.get j)) a := by rwa [shared,right]
  have form : mlcm (B.head (emb a)) (B.order.degree (B.active.get j)) =
      timesVar (B.order.degree (B.active.get j)) i := by rwa [lhs,right]
  obtain ⟨l,_,_,hleft,hright⟩ := B.selected_halves emb before a (i,j) (I.monic j) pick' form
  have early := retained_first_divisor emb before B.head _ a pick'
  have left : B.endpoint p.1 = B.stored (emb a) := by
    unfold ReturnTable.endpoint
    have find := (List.find?_ofFn_eq_some (b := B.stored (emb a)) (f := B.stored)
      (p := fun f => decide ((B.order.degree f : Mono r) = p.1))).mpr
      ⟨decide_eq_true lhs,emb a,rfl,fun l h eq => early l h (by
        rw [lhs,show B.head l = p.1 from of_decide_eq_true eq]; exact le_mlcm_left _ _)⟩
    rw [find]; rfl
  have rhs : B.endpoint p.2 = B.active.get j := right ▸ I.active_lookup j
  have T : pairLcm B.order (B.paired p) =
      Finsupp.equivFunOnFinite.symm (timesVar (B.order.degree (B.active.get j)) i) := by
    unfold pairLcm ReturnTable.paired
    dsimp only
    rw [left,rhs]
    exact Finsupp.ext (congrFun form)
  dsimp only
  rw [T,left,rhs]
  exact ⟨⟨l,hleft.symm⟩,hright⟩

theorem scheduled_seeds (pending : Finset (Edge r))
    (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) :
    let Q := insertLayer (headsOf B.order old) pending (headsOf B.order B.active)
    let selected := Q.filter fun p => (mlcm p.1 p.2).deg = e+1
    Set.range (extraProducts B.active) ⊆ B.scheduledSeeds selected ∧
      B.scheduledSeeds selected ⊆ Set.range B.reducers ∪ Set.range (extraProducts B.active) := by
  intro Q selected
  have eq := selected_pairs_eq_created _ _ _ e above I.unique I.degree I.fresh I.covered
  change selected = _ at eq
  constructor
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    let v := (B.order.degree (B.active.get j) : Mono r)
    have hv : v ∈ headsOf B.order B.active := List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩
    obtain ⟨p,hp,right,shape⟩ := created_covers_variables _ _ e I.unique I.degree I.fresh I.covered v hv i
    have halves := I.prefix_halves hp j right.symm i (shape.trans (congrArg (fun w => timesVar w i) right.symm))
    exact ⟨_,⟨p,eq.symm ▸ hp,rfl⟩,Or.inr halves.2⟩
  · rintro f ⟨_,⟨p,hp,rfl⟩,hf⟩
    have hc := eq ▸ hp
    obtain ⟨pre,post,split,_⟩ := (mem_createdPairs ..).mp hc
    have hv : p.2 ∈ headsOf B.order B.active := by simp [split]
    obtain ⟨g,hg,right⟩ := List.mem_map.mp hv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    have d := I.degree _ hv
    have total := (mem_filter.mp hp).2
    have div := le_mlcm_right p.1 p.2
    obtain ⟨i,shape⟩ := mdiv_eq_single div (by have := deg_mdiv div; omega)
    obtain ⟨left,extra⟩ := I.prefix_halves hc j right i shape
    rcases hf with h | h
    · exact Or.inl (h ▸ left)
    · exact Or.inr ⟨(i,j),extra.symm.trans h⟩

/-- Apply ordinary symbolic preprocessing to the endpoint polynomials of
the actual degree batch. Its polynomial rows agree with the Schur table. -/
theorem scheduled_matrix (pending : Finset (Edge r))
    (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) :
    let Q := insertLayer (headsOf B.order old) pending (headsOf B.order B.active)
    let selected := Q.filter fun p => (mlcm p.1 p.2).deg = e+1
    matrixRows B.order B.stored (B.scheduledSeeds selected) =
      Set.range B.reducers ∪ Set.range (extraProducts B.active) := by
  obtain ⟨extras,halves⟩ := I.scheduled_seeds pending above
  exact B.matrix_rows _ extras halves

end LayerInsertion
end F4Support.AffineReturns
