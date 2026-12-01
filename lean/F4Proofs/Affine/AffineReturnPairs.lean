import F4Proofs.Algorithm.Pairs
import F4Proofs.Staircase.Staircase

namespace F4Support.AffineReturns

open Pairs Finset

variable {r k : ℕ}

def timesVar (v : Mono r) (i : Fin r) : Mono r :=
  fun j => v j + if j = i then 1 else 0

theorem var_injective (v : Mono r) : Function.Injective (timesVar v) := by
  intro i j eq
  by_contra ne
  have := congrFun eq i
  simp [timesVar, ne] at this

private theorem le_var {v u : Mono r} {i : Fin r} (lo : v ≤ u) (hi : u ≤ timesVar v i) :
    u = v ∨ u = timesVar v i := by
  by_cases eq : u i = v i
  · left
    funext j
    by_cases ji : j = i
    · simpa [ji] using eq
    · exact le_antisymm (by simpa [timesVar, ji] using hi j) (lo j)
  · right
    funext j
    by_cases ji : j = i
    · subst j
      have h := hi i
      have l : v i < u i := lt_of_le_of_ne (lo i) (Ne.symm eq)
      simp [timesVar] at h ⊢
      omega
    · simpa [timesVar, ji] using le_antisymm
        (by simpa [timesVar, ji] using hi j : u j ≤ v j) (lo j)

/-- Candidate filtering and the earliest equal-lcm tie break at one insertion.
The old heads are indexed in their actual insertion order. -/
def retained (old : Fin k → Mono r) (v : Mono r) (a : Fin k) : Prop :=
  (¬ ∃ b, mlcm (old b) v < mlcm (old a) v) ∧
  ∀ b < a, mlcm (old b) v ≠ mlcm (old a) v

private theorem variable_candidate (old : Fin k → Mono r) (v : Mono r)
    (fresh : ∀ a, ¬ old a ≤ v)
    (covered : ∀ i, ∃ a, old a ≤ timesVar v i) (i : Fin r) :
    ∃ a, mlcm (old a) v = timesVar v i := by
  obtain ⟨a, ha⟩ := covered i
  have hi := mlcm_le ha (show v ≤ timesVar v i from fun j => Nat.le_add_right ..)
  rcases le_var (le_mlcm_right (old a) v) hi with eq | eq
  · exact False.elim (fresh a (eq ▸ le_mlcm_left (old a) v))
  · exact ⟨a, eq⟩

private theorem variable_minimal (old : Fin k → Mono r) (v : Mono r)
    (fresh : ∀ a, ¬ old a ≤ v) (i : Fin r) (a : Fin k) :
    ¬ mlcm (old a) v < timesVar v i := by
  intro lt
  rcases le_var (le_mlcm_right (old a) v) lt.le with eq | eq
  · exact fresh a (eq ▸ le_mlcm_left (old a) v)
  · exact lt.ne eq

/-- Every surviving pair has lcm xᵢv, and every i has exactly one surviving
endpoint. This uses the two filters, including their insertion-order tie break. -/
theorem retained_variables (old : Fin k → Mono r) (v : Mono r)
    (fresh : ∀ a, ¬ old a ≤ v)
    (covered : ∀ i : Fin r, ∃ a, old a ≤ (fun j => v j + if j = i then 1 else 0)) :
    (∀ a, retained old v a → ∃ i, mlcm (old a) v = timesVar v i) ∧
    (∀ i, ∃! a, retained old v a ∧ mlcm (old a) v = timesVar v i) := by
  classical
  constructor
  · intro a ha
    obtain ⟨i, hi⟩ : ∃ i, v i < old a i := by
      by_contra! h
      exact fresh a h
    have le : timesVar v i ≤ mlcm (old a) v := by
      intro j
      by_cases ji : j = i
      · subst j
        exact (by simpa [timesVar] using hi : timesVar v i i ≤ old a i).trans (le_mlcm_left (old a) v i)
      · simpa [timesVar, ji] using le_mlcm_right (old a) v j
    obtain ⟨b, hb⟩ := variable_candidate old v fresh covered i
    refine ⟨i, le_antisymm ?_ le⟩
    by_contra bad
    exact ha.1 ⟨b, hb ▸ lt_of_le_not_ge le bad⟩
  · intro i
    let candidates := univ.filter fun a => mlcm (old a) v = timesVar v i
    obtain ⟨a, ha⟩ := variable_candidate old v fresh covered i
    have ne : candidates.Nonempty := ⟨a, by simpa [candidates] using ha⟩
    let first := candidates.min' ne
    have eq : mlcm (old first) v = timesVar v i := by
      have hm : first ∈ candidates := min'_mem _ _
      simpa [candidates] using hm
    have early (b) (hb : mlcm (old b) v = timesVar v i) : first ≤ b :=
      min'_le _ _ (by simpa [candidates] using hb)
    refine ⟨first, ⟨⟨?_, ?_⟩, eq⟩, ?_⟩
    · rintro ⟨b, lt⟩
      exact variable_minimal old v fresh i b (eq ▸ lt)
    · intro b lt hb
      exact (not_le_of_gt lt) (early b (hb.trans eq))
    · rintro b ⟨hb, beq⟩
      exact le_antisymm (le_of_not_gt fun lt => hb.2 first lt (eq.trans beq.symm)) (early b beq)

/-- Distinct same-layer heads cannot trigger the two-proper-divisor
deletion test on a pending pair whose later endpoint is v and lcm is xᵢv. -/
theorem same_layer_preserves {v w : Mono r} (i : Fin r) (degree : w.deg = v.deg)
    (distinct : w ≠ v) : ¬ mlcm w v < timesVar v i := by
  intro lt
  rcases le_var (le_mlcm_right w v) lt.le with eq | eq
  · have le : w ≤ v := eq ▸ le_mlcm_left w v
    exact (SquareMQ.degree_lt_of_proper_divisor le distinct).ne degree
  · exact lt.ne eq

/-- The finset of new pairs, represented by indices of their old endpoints. -/
noncomputable def newPairs (old : Fin k → Mono r) (v : Mono r) : Finset (Fin k) := by
  classical
  exact univ.filter (retained old v)

/-- Exactly r pairs are created at insertion, all of actual degree deg v + 1. -/
theorem new_pairs_count (old : Fin k → Mono r) (v : Mono r) (fresh : ∀ a, ¬ old a ≤ v)
    (covered : ∀ i, ∃ a, old a ≤ timesVar v i) :
    (newPairs old v).card = r ∧
      ∀ a ∈ newPairs old v, (mlcm (old a) v).deg = v.deg + 1 := by
  classical
  obtain ⟨only,each⟩ := retained_variables old v fresh covered
  have mem (a) : a ∈ newPairs old v ↔ retained old v a := by simp [newPairs]
  constructor
  · have count : (univ : Finset (Fin r)).card = (newPairs old v).card := by
      apply card_bij (fun i _ => (each i).exists.choose)
      · intro i _
        exact (mem _).mpr (each i).exists.choose_spec.1
      · intro i _ j _ eq
        apply var_injective v
        exact (each i).exists.choose_spec.2.symm.trans (eq ▸ (each j).exists.choose_spec.2)
      · intro a ha
        obtain ⟨i, hi⟩ := only a ((mem a).mp ha)
        exact ⟨i, mem_univ _, (each i).unique (each i).exists.choose_spec ⟨(mem a).mp ha, hi⟩⟩
    simpa using count.symm
  · intro a ha
    obtain ⟨i, hi⟩ := only a ((mem a).mp ha)
    rw [hi]
    exact deg_add_single v i 1

/-- The old-queue deletion predicate in step 3 of the insertion update. -/
def survivesInsertion (p : Mono r × Mono r) (w : Mono r) : Prop :=
  ¬ (mlcm p.1 w < mlcm p.1 p.2 ∧ mlcm p.2 w < mlcm p.1 p.2)

open scoped Classical

/-- Higher pending pairs stay out of a return upon deletion. All earlier
pairs from the same layer survive insertion of its next fresh head. -/
theorem surviving_layer_filter (pending : Finset (Mono r × Mono r)) (w : Mono r)
    (sameLayer : ∀ p ∈ pending, (mlcm p.1 p.2).deg ≤ w.deg+1 →
      p.2.deg = w.deg ∧ p.2 ≠ w ∧ ∃ i, mlcm p.1 p.2 = timesVar p.2 i) :
    let small := fun p : Mono r × Mono r => (mlcm p.1 p.2).deg ≤ w.deg+1
    (pending.filter (fun p => survivesInsertion p w)).filter small = pending.filter small := by
  classical
  dsimp only
  ext p
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hp,hd⟩
    obtain ⟨same,ne,i,eq⟩ := sameLayer p hp hd
    refine ⟨⟨hp,fun del => ?_⟩,hd⟩
    exact same_layer_preserves i same.symm ne.symm (by simpa [mlcm_comm p.2 w, eq] using del.2)

/-- The pair queue after the four steps of a single insertion. -/
noncomputable def insertQueue (old : Fin k → Mono r) (v : Mono r)
    (pending : Finset (Mono r × Mono r)) :=
  (pending.filter (fun p => survivesInsertion p v)) ∪
    ((newPairs old v).image fun a => (old a, v))

/-- Invariant while the heads of a single return layer are being inserted.
Pairs above e+1 may still be deleted or remain pending. -/
structure LayerQueue (e : ℕ) (seen : Finset (Mono r))
    (pending : Finset (Mono r × Mono r)) : Prop where
  shape : ∀ p ∈ pending, (mlcm p.1 p.2).deg ≤ e+1 →
    p.2 ∈ seen ∧ p.2.deg = e ∧ ∃ i, mlcm p.1 p.2 = timesVar p.2 i
  count : (pending.filter fun p => (mlcm p.1 p.2).deg ≤ e+1).card = seen.card * r

theorem layer_queue_open {e : ℕ} {pending : Finset (Mono r × Mono r)}
    (higher : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) : LayerQueue e ∅ pending := by
  constructor
  · intro p hp hd
    exact False.elim ((higher p hp).not_ge hd)
  · simp [filter_eq_empty_iff.mpr (fun p hp => (higher p hp).not_ge)]

theorem layer_queue_insert {e : ℕ} {seen : Finset (Mono r)} {pending : Finset (Mono r × Mono r)}
    (state : LayerQueue e seen pending) (old : Fin k → Mono r) (v : Mono r)
    (degree : v.deg = e) (newHead : v ∉ seen) (fresh : ∀ a, ¬ old a ≤ v)
    (covered : ∀ i, ∃ a, old a ≤ timesVar v i) :
    LayerQueue e (insert v seen) (insertQueue old v pending) := by
  classical
  let small := fun p : Mono r × Mono r => (mlcm p.1 p.2).deg ≤ e+1
  let created := (newPairs old v).image fun a => (old a, v)
  have retainedMem {a} (ha : a ∈ newPairs old v) : retained old v a := by
    simpa [newPairs] using ha
  have oldFilter : (pending.filter (fun p => survivesInsertion p v)).filter small =
      pending.filter small := by
    change (pending.filter _).filter (fun p => (mlcm p.1 p.2).deg ≤ e+1) = _
    subst e
    apply surviving_layer_filter
    intro p hp hd
    obtain ⟨inSeen,deg,shape⟩ := state.shape p hp hd
    exact ⟨deg, fun eq => newHead (eq ▸ inSeen), shape⟩
  have createdSmall : ∀ p ∈ created, small p := by
    rintro _ hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact ((new_pairs_count old v fresh covered).2 a ha).le.trans (by omega)
  have disj : Disjoint (pending.filter small) created := by
    apply disjoint_left.mpr
    rintro p hp hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact newHead (state.shape _ (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
  have size : created.card = r := by
    dsimp [created]
    rw [card_image_iff.mpr ?_, (new_pairs_count old v fresh covered).1]
    intro a ha b hb equal
    have same : mlcm (old a) v = mlcm (old b) v :=
      congrArg (fun p : Mono r × Mono r => mlcm p.1 p.2) equal
    apply le_antisymm
    · exact le_of_not_gt fun lt => (retainedMem ha).2 b lt same.symm
    · exact le_of_not_gt fun lt => (retainedMem hb).2 a lt same
  constructor
  · intro p hp hd
    rcases mem_union.mp hp with prev | added
    · obtain ⟨hs,deg,shape⟩ := state.shape p (mem_filter.mp prev).1 hd
      exact ⟨mem_insert_of_mem hs,deg,shape⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp added
      exact ⟨mem_insert_self ..,degree,(retained_variables old v fresh covered).1 a (retainedMem ha)⟩
  · change (((pending.filter (fun p => survivesInsertion p v)) ∪ created).filter small).card = _
    rw [filter_union, oldFilter, filter_eq_self.mpr createdSmall, card_union_of_disjoint disj,
      size, state.count, card_insert_of_notMem newHead, Nat.add_mul, Nat.one_mul]

/-- When the layer is complete, the low queue is exactly the batch at e+1.
If its cardinal is positive, no lower degree is pending. -/
theorem layer_queue_batch {e : ℕ} {seen : Finset (Mono r)} {pending : Finset (Mono r × Mono r)}
    (state : LayerQueue e seen pending) :
    (∀ p ∈ pending, e+1 ≤ (mlcm p.1 p.2).deg) ∧
    (pending.filter fun p => (mlcm p.1 p.2).deg = e+1).card = seen.card * r := by
  have exactDeg (p) (hp : p ∈ pending) (hd : (mlcm p.1 p.2).deg ≤ e+1) :
      (mlcm p.1 p.2).deg = e+1 := by
    obtain ⟨_, deg, i, eq⟩ := state.shape p hp hd
    rw [eq, ← deg]
    exact deg_add_single p.2 i 1
  constructor
  · intro p hp
    by_contra! lt
    exact lt.ne (exactDeg p hp lt.le)
  · rw [← state.count]
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.le⟩, fun h => ⟨h.1,exactDeg p h.1 h.2⟩⟩

/-- Insert the actual ordered list of echelon heads before selecting the
next matrix. Old basis rows remain available throughout the sweep. -/
noncomputable def insertLayer (old : List (Mono r)) (pending : Finset (Mono r × Mono r)) :
    List (Mono r) → Finset (Mono r × Mono r)
  | [] => pending
  | v :: vs => insertLayer (old ++ [v]) (insertQueue old.get v pending) vs

private theorem equal_of_divides_same_degree {u v : Mono r} (le : u ≤ v) (deg : u.deg = v.deg) :
    u = v := by
  by_contra ne
  exact (SquareMQ.degree_lt_of_proper_divisor le ne).ne deg

private theorem insertLayer_invariant {old todo : List (Mono r)}
    {pending : Finset (Mono r × Mono r)} {e : ℕ} {seen : Finset (Mono r)}
    (state : LayerQueue e seen pending) (unique : todo.Nodup)
    (unseen : ∀ v ∈ todo, v ∉ seen)
    (degree : ∀ v ∈ todo, v.deg = e)
    (fresh : ∀ v ∈ todo, ∀ u ∈ old, ¬ u ≤ v)
    (covered : ∀ v ∈ todo, ∀ i, ∃ u ∈ old, u ≤ timesVar v i) :
    LayerQueue e (seen ∪ todo.toFinset) (insertLayer old pending todo) := by
  classical
  induction todo generalizing old seen pending with
  | nil => simpa [insertLayer] using state
  | cons v vs ih =>
    have top : v ∈ v :: vs := List.mem_cons_self
    have fromTail (w) (hw : w ∈ vs) : w ∈ v::vs := List.mem_cons_of_mem v hw
    have add := layer_queue_insert state old.get v (degree v top) (unseen v top)
      (fun a => fresh v top _ (List.get_mem ..)) (fun i => by
        obtain ⟨u,hu,div⟩ := covered v top i
        obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hu
        exact ⟨a,div⟩)
    have tailFresh : ∀ w ∈ vs, ∀ u ∈ old ++ [v], ¬ u ≤ w := by
      intro w hw u hu div
      rw [List.mem_append] at hu
      rcases hu with prev | new
      · exact fresh w (fromTail _ hw) u prev div
      · have uv : u = v := by simpa using new
        subst u
        have eq := equal_of_divides_same_degree div ((degree v top).trans (degree w (fromTail _ hw)).symm)
        exact (List.nodup_cons.mp unique).1 (eq ▸ hw)
    have next := ih add (List.nodup_cons.mp unique).2
      (fun w hw => by
        simp only [mem_insert,not_or]
        exact ⟨fun eq => (List.nodup_cons.mp unique).1 (eq ▸ hw),unseen w (fromTail _ hw)⟩)
      (fun w hw => degree w (fromTail _ hw)) tailFresh
      (fun w hw i => by
        obtain ⟨u,hu,dvd⟩ := covered w (fromTail _ hw) i
        exact ⟨u,List.mem_append_left _ hu,dvd⟩)
    simpa [insertLayer, Finset.union_insert, Finset.insert_union] using next

/-- The queue after the whole layer, starting above e+1. If the layer is
nonempty and r>0, the next minimum-degree selection therefore has exactly
r times its length pairs and actual degree e+1. -/
theorem complete_layer_batch (old todo : List (Mono r)) (pending : Finset (Mono r × Mono r)) (e : ℕ)
    (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg) (unique : todo.Nodup)
    (degree : ∀ v ∈ todo, v.deg = e) (fresh : ∀ v ∈ todo, ∀ u ∈ old, ¬ u ≤ v)
    (covered : ∀ v ∈ todo, ∀ i, ∃ u ∈ old, u ≤ timesVar v i) :
    let Q := insertLayer old pending todo
    (∀ p ∈ Q, e+1 ≤ (mlcm p.1 p.2).deg) ∧
      (Q.filter fun p => (mlcm p.1 p.2).deg = e+1).card = r * todo.length := by
  have state := insertLayer_invariant (layer_queue_open above) unique
    (by simp) degree fresh covered
  simpa [List.toFinset_card_of_nodup unique,Nat.mul_comm] using layer_queue_batch state

/-- Once J and the next standard layer have been filled, every variable
multiple is covered and every head of the current layer is fresh. Thus the
queue selects r times the number of standard monomials. J is any upward-
closed monomial ideal; the square staircase predicate is unnecessary. -/
theorem standard_layer_batch (J : Set (Mono r)) (e : ℕ)
    (up : ∀ g ∈ J, ∀ m, g ≤ m → m ∈ J)
    (old todo : List (Mono r)) (pending : Finset (Mono r × Mono r))
    (above : ∀ p ∈ pending, e+1 < (mlcm p.1 p.2).deg)
    (oldHeads : ∀ u ∈ old, u ∈ J ∨ e < u.deg)
    (minimalPresent : ∀ u, SquareMQ.Minimal J u → u ∈ old)
    (upperPresent : ∀ m ∈ SquareMQ.standardSlice J (e+1), m ∈ old)
    (unique : todo.Nodup) (current : todo.toFinset = SquareMQ.standardSlice J e) :
    let Q := insertLayer old pending todo
    (∀ p ∈ Q, e+1 ≤ (mlcm p.1 p.2).deg) ∧
      (Q.filter fun p => (mlcm p.1 p.2).deg = e+1).card =
        r * (SquareMQ.standardSlice J e).card := by
  classical
  have std {v} (hv : v ∈ todo) : v.deg = e ∧ v ∉ J := by
    have mem := List.mem_toFinset.mpr hv
    rw [current,SquareMQ.standardSlice,mem_filter,mem_degSlice] at mem
    exact mem
  have count := complete_layer_batch old todo pending e above unique
    (fun _ hv => (std hv).1) (fun v hv u hu div => by
      rcases oldHeads u hu with inJ | high
      · exact (std hv).2 (up u inJ v div)
      · have le : u.deg ≤ v.deg := sum_le_sum fun i _ => div i
        exact high.not_ge (le.trans (std hv).1.le))
    (fun v hv i => by
      by_cases inJ : timesVar v i ∈ J
      · obtain ⟨g,minimal,div⟩ := SquareMQ.exists_minimal_divisor inJ
        exact ⟨g,minimalPresent _ minimal,div⟩
      · have degree : (timesVar v i).deg = e+1 := (deg_add_single v i 1).trans (by rw [(std hv).1])
        have mem : timesVar v i ∈ SquareMQ.standardSlice J (e+1) :=
          mem_filter.mpr ⟨mem_degSlice.mpr degree,inJ⟩
        exact ⟨_,upperPresent _ mem,le_rfl⟩)
  simpa [← current,List.toFinset_card_of_nodup unique] using count

/-- Certificate bound for the earliest reducer at a present return column.
Before the current layer, old heads have ordinary degree certificates or
belong to earlier, higher layers. Every degree-(e+1) column is covered by
that prefix (by J or by the completed layer). A current-layer row can
therefore only be used at its own degree. -/
theorem earliest_reducer_certificate {e t oldEnd layerStart : ℕ}
    (head : Fin k → Mono r) (cert : Fin k → ℕ) (col : Mono r)
    (small : col.deg ≤ e+1) (time : e+1 ≤ t)
    (ordinary : ∀ a : Fin k, a.val < oldEnd → cert a ≤ (head a).deg)
    (previous : ∀ a : Fin k, oldEnd ≤ a.val → a.val < layerStart →
      e+1 ≤ (head a).deg ∧ cert a ≤ t)
    (current : ∀ a : Fin k, layerStart ≤ a.val → (head a).deg = e ∧ cert a ≤ t)
    (covered : col.deg = e+1 → ∃ a : Fin k, a.val < layerStart ∧ head a ≤ col)
    (a : Fin k) (divides : head a ≤ col)
    (earliest : ∀ b : Fin k, b < a → ¬ head b ≤ col) :
    cert a + (col.deg - (head a).deg) ≤ t := by
  have le : (head a).deg ≤ col.deg := sum_le_sum fun j _ => divides j
  by_cases first : a.val < oldEnd
  · have := ordinary a first
    omega
  by_cases before : a.val < layerStart
  · obtain ⟨deg, bound⟩ := previous a (by omega) before
    omega
  · obtain ⟨deg, bound⟩ := current a (by omega)
    have short : col.deg ≠ e+1 := by
      intro eq
      obtain ⟨b,hb,dvd⟩ := covered eq
      exact earliest b (show b.val < a.val by omega) dvd
    omega

end F4Support.AffineReturns
