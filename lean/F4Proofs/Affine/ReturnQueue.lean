import F4Proofs.Affine.AffineReturnPairs

namespace F4Support.AffineReturns
open Pairs Finset
open scoped Classical
variable {r : ℕ}

noncomputable def insertionPairs (old : List (Mono r)) (v : Mono r) :=
  (newPairs old.get v).image (fun i => (old.get i,v))

/-- All pairs created in the insertion prefixes of one layer. -/
noncomputable def createdPairs (old : List (Mono r)) : List (Mono r) → Finset (Mono r × Mono r)
  | [] => ∅
  | v :: vs => insertionPairs old v ∪ createdPairs (old ++ [v]) vs

/-- Recover the exact insertion prefix and retained endpoint of a created pair. -/
theorem mem_createdPairs (old todo : List (Mono r)) (p : Mono r × Mono r) :
    p ∈ createdPairs old todo ↔ ∃ pre post, todo = pre ++ p.2 :: post ∧
      p ∈ insertionPairs (old ++ pre) p.2 := by
  induction todo generalizing old with
  | nil => simp [createdPairs]
  | cons v vs ih =>
    rw [createdPairs,mem_union]
    constructor
    · rintro (here | there)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp here
        exact ⟨[],vs,rfl,by rw [List.append_nil]; exact mem_image_of_mem _ hi⟩
      · obtain ⟨pre,post,split,hit⟩ := (ih (old ++ [v])).mp there
        exact ⟨v :: pre,post,by simp [split],by simpa [List.append_assoc] using hit⟩
    · rintro ⟨pre,post,split,hit⟩
      cases pre with
      | nil =>
        obtain ⟨eq,_⟩ := List.cons.inj split
        left
        simpa [eq] using hit
      | cons w pre =>
        obtain ⟨eq,tail⟩ := List.cons.inj split
        right
        apply (ih (old ++ [v])).mpr
        exact ⟨pre,post,tail,by simpa [List.append_assoc,eq] using hit⟩

private theorem tail_fresh {old ws : List (Mono r)} {w : Mono r} {e : ℕ}
    (unique : (w :: ws).Nodup) (degree : ∀ v ∈ w :: ws, v.deg = e)
    (fresh : ∀ v ∈ w :: ws, ∀ u ∈ old, ¬ u ≤ v) :
    ∀ v ∈ ws, ∀ u ∈ old ++ [w], ¬ u ≤ v := by
  intro v hv u hu
  rcases List.mem_append.mp hu with prev | added
  · exact fresh v (List.mem_cons_of_mem _ hv) u prev
  · have eq : u = w := by simpa using added
    subst u
    intro dvd
    have ne : w ≠ v := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ hv)
    exact (SquareMQ.degree_lt_of_proper_divisor dvd ne).ne
      ((degree w List.mem_cons_self).trans (degree v (List.mem_cons_of_mem _ hv)).symm)

/-- Every variable multiple of every active head occurs in the created set.
Coverage by an older head persists when the insertion prefix grows. -/
theorem created_covers_variables (old todo : List (Mono r)) (e : ℕ) (unique : todo.Nodup)
    (degree : ∀ v ∈ todo, v.deg = e) (fresh : ∀ v ∈ todo, ∀ u ∈ old, ¬ u ≤ v)
    (covered : ∀ v ∈ todo, ∀ i, ∃ u ∈ old, u ≤ timesVar v i)
    (v : Mono r) (active : v ∈ todo) (i : Fin r) :
    ∃ p ∈ createdPairs old todo, p.2 = v ∧ mlcm p.1 p.2 = timesVar v i := by
  induction todo generalizing old with
  | nil => simp at active
  | cons w ws ih =>
    have here : w ∈ w :: ws := List.mem_cons_self
    have tail (u) (hu : u ∈ ws) : u ∈ w :: ws := List.mem_cons_of_mem w hu
    rcases List.mem_cons.mp active with rfl | mem
    · have every (l) : ∃ j, old.get j ≤ timesVar v l := by
        obtain ⟨u,hu,le⟩ := covered v here l
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
        exact ⟨j,le⟩
      obtain ⟨j,⟨pick,shape⟩,_⟩ := (retained_variables old.get v
        (fun j => fresh v here _ (List.get_mem ..)) every).2 i
      exact ⟨(old.get j,v),mem_union_left _ (mem_image_of_mem _ (by simpa [newPairs] using pick)),rfl,shape⟩
    · have nextFresh := tail_fresh unique degree fresh
      obtain ⟨p,hp,eq,shape⟩ := ih (old ++ [w]) (List.nodup_cons.mp unique).2
        (fun u hu => degree u (tail _ hu)) nextFresh (fun u hu l => by
          obtain ⟨a,ha,le⟩ := covered u (tail _ hu) l
          exact ⟨a,List.mem_append_left _ ha,le⟩) mem
      exact ⟨p,mem_union_right _ hp,eq,shape⟩

private theorem insertLayer_low_pairs {old todo : List (Mono r)} {e : ℕ}
    {seen : Finset (Mono r)} {pending : Finset (Mono r × Mono r)}
    (state : LayerQueue e seen pending) (unique : todo.Nodup)
    (unseen : ∀ v ∈ todo, v ∉ seen)
    (degree : ∀ v ∈ todo, v.deg = e) (fresh : ∀ v ∈ todo, ∀ u ∈ old, ¬ u ≤ v)
    (covered : ∀ v ∈ todo, ∀ i, ∃ u ∈ old, u ≤ timesVar v i) :
    let small := fun p : Mono r × Mono r => (mlcm p.1 p.2).deg ≤ e+1
    (insertLayer old pending todo).filter small = pending.filter small ∪ createdPairs old todo := by
  intro small
  induction todo generalizing old seen pending with
  | nil => simp [insertLayer,createdPairs]
  | cons v vs ih =>
    have mem : v ∈ v :: vs := List.mem_cons_self
    have tail (w) (hw : w ∈ vs) : w ∈ v :: vs := List.mem_cons_of_mem v hw
    have freshV (j) := fresh v mem _ (List.get_mem old j)
    have coverV (i) : ∃ j, old.get j ≤ timesVar v i := by
      obtain ⟨u,hu,le⟩ := covered v mem i
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨j,le⟩
    have next := layer_queue_insert state old.get v (degree v mem) (unseen v mem) freshV coverV
    have nextFresh := tail_fresh unique degree fresh
    have step := ih next (List.nodup_cons.mp unique).2 (fun w hw => by
      simp only [mem_insert,not_or]
      exact ⟨fun eq => (List.nodup_cons.mp unique).1 (eq ▸ hw),unseen w (tail _ hw)⟩)
      (fun w hw => degree w (tail _ hw)) nextFresh (fun w hw i => by
        obtain ⟨u,hu,le⟩ := covered w (tail _ hw) i
        exact ⟨u,List.mem_append_left _ hu,le⟩)
    have preserve : (pending.filter (fun p => survivesInsertion p v)).filter small = pending.filter small := by
      have eq := degree v mem
      subst e
      apply surviving_layer_filter
      intro p hp hd
      obtain ⟨seenP,d,shape⟩ := state.shape p hp hd
      exact ⟨d,fun eq => unseen v mem (eq ▸ seenP),shape⟩
    let made := (newPairs old.get v).image fun i => (old.get i,v)
    have fits : made.filter small = made := filter_eq_self.mpr (by
      rintro _ hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      have h := (new_pairs_count old.get v freshV coverV).2 i hi
      change (mlcm (old.get i) v).deg ≤ e+1
      rw [h,degree v mem])
    change (insertLayer (old ++ [v]) (insertQueue old.get v pending) vs).filter small =
      pending.filter small ∪ (made ∪ createdPairs (old ++ [v]) vs)
    rw [step]
    change ((pending.filter _ ∪ made).filter small) ∪ _ = _
    rw [filter_union,preserve,fits,union_assoc]

/-- The selected degree-(e+1) batch is exactly the set of pairs created at
the actual insertion prefixes. No old pending pair contributes, and every
new pair survives the rest of the layer. -/
theorem selected_pairs_eq_created (old todo : List (Mono r)) (pending : Finset (Mono r × Mono r))
    (e : ℕ) (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) (unique : todo.Nodup)
    (degree : ∀ v ∈ todo, v.deg = e) (fresh : ∀ v ∈ todo, ∀ u ∈ old, ¬ u ≤ v)
    (covered : ∀ v ∈ todo, ∀ i, ∃ u ∈ old, u ≤ timesVar v i) :
    ((insertLayer old pending todo).filter fun p => (mlcm p.1 p.2).deg = e+1) =
      createdPairs old todo := by
  have low := insertLayer_low_pairs (layer_queue_open above) unique (by simp) degree fresh covered
  have floor := (complete_layer_batch old todo pending e above unique degree fresh covered).1
  have empty : (pending.filter fun p => (mlcm p.1 p.2).deg ≤ e+1) = ∅ :=
    filter_eq_empty_iff.mpr fun p hp => (above p hp).not_ge
  simp only [empty,empty_union] at low
  rw [← low]
  ext p
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,le_antisymm h.2 (floor _ h.1)⟩⟩

end F4Support.AffineReturns
