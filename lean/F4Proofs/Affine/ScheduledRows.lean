import F4Proofs.Affine.ScheduledMatrix

namespace F4Support.AffineReturns
open Finset DegreeCompletion Pairs
open scoped Classical
variable {K : Type*} [Field K] {r k e : ℕ}

/-- A head determines the polynomial stored at that head. Repetitions of the
same input polynomial are harmless. -/
def HeadDeterminesRow (m : MonomialOrder (Fin r)) (rows : List (Poly K r)) : Prop :=
  Set.InjOn (fun f : Poly K r => (m.degree f : Mono r)) {f | f ∈ rows}

namespace ReturnTable
variable (B : ReturnTable K r k e)

theorem endpoint_spec {v : Mono r} (hv : v ∈ headsOf B.order (List.ofFn B.stored)) :
    B.endpoint v ∈ List.ofFn B.stored ∧ (B.order.degree (B.endpoint v) : Mono r) = v := by
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hv
  unfold endpoint
  cases h : (List.ofFn B.stored).find? (fun p => decide ((B.order.degree p : Mono r) = v)) with
  | none => exact ((List.find?_eq_none.mp h) _ hg (decide_eq_true eq)).elim
  | some p =>
    have test := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true test⟩

end ReturnTable

namespace LayerInsertion
variable {B : ReturnTable K r k e} {old : List (Poly K r)} (I : LayerInsertion B old)
include I

theorem preserves_heads (prior : HeadDeterminesRow B.order old) :
    HeadDeterminesRow B.order (List.ofFn B.stored) := by
  rw [I.stored]
  intro f hf g hg same
  have avoid {f g} (hf : f ∈ B.active) (hg : g ∈ old) :
      ¬ (B.order.degree g : Mono r) ≤ B.order.degree f :=
    I.fresh _ (List.mem_map.mpr ⟨_,hf,rfl⟩) _ (List.mem_map.mpr ⟨_,hg,rfl⟩)
  rcases List.mem_append.mp hf with fOld | fNew <;> rcases List.mem_append.mp hg with gOld | gNew
  · exact prior fOld gOld same
  · exact (avoid gNew fOld same.le).elim
  · exact (avoid fNew gOld same.ge).elim
  · exact List.inj_on_of_nodup_map I.unique fNew gNew same

/-- Endpoint lookup reconstructs exactly the polynomial pairs selected by
the round-state interface. This holds for any history of processed pairs. -/
theorem selection_eq (prior : HeadDeterminesRow B.order old) (pending : Finset (Edge r))
    (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) (processed : Set (PolyPair r K)) :
    let Q := insertLayer (headsOf B.order old) pending (headsOf B.order B.active)
    let state : RoundState r K := ⟨List.ofFn B.stored,Q,processed⟩
    selectedRows B.order state (e+1) = B.paired '' (selectedEdges state (e+1) : Set (Edge r)) := by
  intro Q state
  have actual := selected_pairs_eq_created _ _ _ e above I.unique I.degree I.fresh I.covered
  have endpoints {p : Edge r} (hp : p ∈ selectedEdges state (e+1)) :
      p.1 ∈ headsOf B.order state.rows ∧ p.2 ∈ headsOf B.order state.rows := by
    change p ∈ Q.filter _ at hp
    obtain ⟨pre,post,split,hit⟩ := (mem_createdPairs ..).mp (actual ▸ hp)
    obtain ⟨a,_,eq⟩ := mem_image.mp hit
    have left : (headsOf B.order old ++ pre).get a = p.1 := congrArg Prod.fst eq
    have oldHit : p.1 ∈ headsOf B.order old ++ pre := left ▸ List.get_mem _ a
    change (p.1 ∈ headsOf B.order (List.ofFn B.stored)) ∧ _
    have lists : headsOf B.order state.rows = (headsOf B.order old ++ pre) ++ p.2 :: post := by
      change headsOf _ (List.ofFn B.stored) = _
      rw [I.stored,headsOf,List.map_append]
      change headsOf _ old ++ headsOf _ B.active = _
      rw [split,List.append_assoc]
    exact ⟨lists ▸ List.mem_append_left _ oldHit,lists ▸ List.mem_append_right _ List.mem_cons_self⟩
  ext pair
  constructor
  · rintro ⟨hf,hg,hp⟩
    obtain ⟨l,r⟩ := endpoints hp
    have left := B.endpoint_spec l
    have right := B.endpoint_spec r
    refine ⟨pairHeads B.order pair,hp,Prod.ext ?_ ?_⟩
    · exact I.preserves_heads prior left.1 hf left.2
    · exact I.preserves_heads prior right.1 hg right.2
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨l,r⟩ := endpoints hp
    have left := B.endpoint_spec l
    have right := B.endpoint_spec r
    exact ⟨left.1,right.1,(show pairHeads B.order (B.paired p) = p from Prod.ext left.2 right.2).symm ▸ hp⟩

end LayerInsertion
end F4Support.AffineReturns
