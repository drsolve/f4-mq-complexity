import F4Proofs.Homogeneous.BatchTrace

namespace F4Support.DegreeCompletion

open MvPolynomial Pairs Mono Finset

variable {K : Type*} [Field K] {r d : ℕ} {m : MonomialOrder (Fin r)}

private noncomputable def exponent (u : Mono r) : Exp r := Finsupp.equivFunOnFinite.symm u

@[simp] private theorem exponent_coe (u : Exp r) : exponent (u : Mono r) = u :=
  Finsupp.equivFunOnFinite.symm_apply_apply u

@[simp] private theorem coe_exponent (u : Mono r) : (exponent u : Mono r) = u :=
  Finsupp.equivFunOnFinite.apply_symm_apply u

/-- Number all columns in a degree slice by the number of smaller monomials.
This also supplies a numbering for skipped degrees that have no matrix. -/
noncomputable def SliceColumns.ofOrder (m : MonomialOrder (Fin r)) (d : ℕ) : SliceColumns m d := by
  classical
  let S := (degSlice r d).image exponent
  have inS {u : Exp r} (hu : u.degree = d) : u ∈ S :=
    mem_image.mpr ⟨(u : Mono r),mem_degSlice.mpr ((exp_degree _).trans hu),exponent_coe _⟩
  let rank := fun u : Exp r => (S.filter fun w => m.toSyn w < m.toSyn u).card
  have strict {u v : Exp r} (hu : u.degree = d) (lt : m.toSyn u < m.toSyn v) : rank u < rank v := by
    apply card_lt_card
    have sub : S.filter (fun w => m.toSyn w < m.toSyn u) ⊆ S.filter (fun w => m.toSyn w < m.toSyn v) :=
      fun _ hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.trans lt⟩
    exact (ssubset_iff_of_subset sub).2 ⟨u,mem_filter.mpr ⟨inS hu,lt⟩,fun h => (mem_filter.mp h).2.false⟩
  have inj {u v : Exp r} (hu : u.degree = d) (hv : v.degree = d) (eq : rank u = rank v) : u = v := by
    rcases lt_trichotomy (m.toSyn u) (m.toSyn v) with h | h | h
    · exact ((strict hu h).ne eq).elim
    · exact m.toSyn.injective h
    · exact ((strict hv h).ne eq.symm).elim
  let read := fun k => if h : ∃ v : Exp r, v.degree = d ∧ rank v = k then some h.choose else none
  refine ⟨rank,read,?_,?_,?_⟩
  · intro u hu
    have h : ∃ v : Exp r, v.degree = d ∧ rank v = rank u := ⟨u,hu,rfl⟩
    simp only [read,dif_pos h]
    exact congrArg some (inj h.choose_spec.1 hu h.choose_spec.2)
  · intro k T eq
    dsimp only [read] at eq
    split at eq
    next h => cases Option.some.inj eq; exact ⟨h.choose_spec.2,h.choose_spec.1⟩
    next => contradiction
  · intro u v hu hv lt
    rcases lt_trichotomy (m.toSyn u) (m.toSyn v) with h | h | h
    · exact h
    · exact (lt.ne (congrArg rank (m.toSyn.injective h))).elim
    · exact (lt.asymm (strict hv h)).elim

private theorem column_inj (C : SliceColumns m d) {u v : Exp r}
    (hu : u.degree = d) (hv : v.degree = d) (eq : C.index u = C.index v) : u = v := by
  exact Option.some.inj ((C.atIndex u hu).symm.trans ((congrArg C.read eq).trans (C.atIndex v hv)))

private theorem index_lt (C : SliceColumns m d) {u v : Exp r}
    (hu : u.degree = d) (hv : v.degree = d) (lt : m.toSyn u < m.toSyn v) : C.index u < C.index v := by
  rcases lt_trichotomy (C.index u) (C.index v) with h | h | h
  · exact h
  · exact (lt.ne (congrArg m.toSyn (column_inj C hu hv h))).elim
  · exact (lt.asymm (C.ordered hv hu h)).elim

/-- Transport the normalized halves from their lcm to a common multiple. -/
private theorem half_lift (p : PolyPair r K) (h₁ : m.Monic p.1) (h₂ : m.Monic p.2)
    {T : Exp r} (le : pairLcm m p ≤ T) :
    halfRow m p.1 T - halfRow m p.2 T = monomial (T-pairLcm m p) 1 * m.sPolynomial p.1 p.2 := by
  have shift (u : Exp r) (h : u ≤ pairLcm m p) :
      T-pairLcm m p + (pairLcm m p-u) = T-u := by
    ext j
    have := le j
    have := h j
    change T j - pairLcm m p j + (pairLcm m p j - u j) = T j - u j
    omega
  rw [m.sPolynomial_def,h₁.leadingCoeff_eq_one,h₂.leadingCoeff_eq_one,mul_sub]
  unfold halfRow
  simp only [← mul_assoc,monomial_mul,one_mul]
  rw [← show pairLcm m p = m.degree p.1 ⊔ m.degree p.2 from rfl]
  rw [shift _ le_sup_left,shift _ le_sup_right]

/-- Polynomial degree completion at a queue boundary: every nonzero leading
monomial of the homogeneous ideal slice has a maintained head divisor. -/
theorem ideal_degree_complete (s : RoundState r K) (C : SliceColumns m d)
    (queue : QueueValid m s) (doneRep : Resolved m s)
    (endpoints : ∀ p ∈ s.processed, p.1 ∈ s.rows ∧ p.2 ∈ s.rows)
    (unique : Set.InjOn m.degree {f | f ∈ s.rows})
    (one : ∀ f ∈ s.rows, m.Monic f)
    (homogeneous : ∀ f ∈ s.rows, f.IsHomogeneous (m.degree f).degree)
    (later : ∀ p ∈ s.queue, d < (mlcm p.1 p.2).deg)
    (f : MvPolynomial (Fin r) K) (hf : f.IsHomogeneous d) (nz : f ≠ 0)
    (ideal : f ∈ Ideal.span (Set.range s.rows.get)) :
    ∃ g ∈ s.rows, m.degree g ≤ m.degree f := by
  classical
  let H := headsOf m s.rows
  let pick := fun u : Mono r =>
    if e : ∃ g ∈ s.rows, (m.degree g : Mono r) = u then e.choose else 0
  have chosen {g} (hg : g ∈ s.rows) : pick (m.degree g) = g := by
    have ex : ∃ w ∈ s.rows, (m.degree w : Mono r) = m.degree g := ⟨g,hg,rfl⟩
    rw [show pick (m.degree g) = ex.choose by unfold pick; rw [dif_pos ex]]
    exact unique ex.choose_spec.1 hg (Finsupp.ext (fun i => congrFun ex.choose_spec.2 i))
  let idx := fun u : Mono r => C.index (exponent u)
  let mul := fun u T : Mono r => halfRow m (pick u) (exponent T)
  let rows := fun i : MultipleAt H d => mul i.val.1 i.val.2
  let col := fun i : MultipleAt H d => idx i.val.2
  have deg (u : Mono r) : (exponent u).degree = u.deg := by
    simpa using (exp_degree (exponent u)).symm
  have normal (i : MultipleAt H d) :
      C.coordinate (col i) (rows i) = 1 ∧ ∀ k, col i < k → C.coordinate k (rows i) = 0 := by
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp i.property.1
    have div : m.degree g ≤ exponent i.val.2 := fun j => by
      simpa only [← eq,coe_exponent] using (show i.val.1 j ≤ (exponent i.val.2 : Mono r) j by
        rw [coe_exponent]; exact i.property.2.1 j)
    obtain ⟨h₁,h₂⟩ := half_head m (one g hg) div
    unfold rows mul
    rw [← eq,chosen hg]
    exact normalized_at C ((deg _).trans i.property.2.2) h₁ h₂
  have gen (g) (hg : g ∈ s.rows) (a : Exp r) (hdeg : (a+m.degree g).degree = d) :
      ∃ i : MultipleAt H d, col i = C.index (a+m.degree g) ∧ rows i = monomial a 1 * g := by
    refine ⟨⟨(m.degree g,a+m.degree g),List.mem_map.mpr ⟨g,hg,rfl⟩,
      (show m.degree g ≤ a+m.degree g from le_add_left le_rfl), (exp_degree _).trans hdeg⟩,?_,?_⟩
    · exact congrArg C.index (exponent_coe (a+m.degree g))
    · change halfRow m (pick (m.degree g)) (exponent ((a+m.degree g : Exp r) : Mono r)) = _
      rw [chosen hg,exponent_coe,halfRow,add_tsub_cancel_right]
  have lower {T : Exp r} (ht : T.degree = d) :
      lowerMultiples m (oldLabels m s.rows.get) T ≤ below (K := K) rows col (C.index T) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,a,hd,lt,rfl⟩
    obtain ⟨w,cw,rw'⟩ := gen _ (List.get_mem ..) a (hd.trans ht)
    exact Submodule.subset_span ⟨w,cw ▸ index_lt C (hd.trans ht) ht lt,rw'⟩
  have ht : (m.degree f).degree = d := by
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using hf (m.coeff_degree_ne_zero_iff.mpr nz)
  let bound := (degSlice r d).sup idx + 1
  have inRows : f ∈ below (K := K) rows col bound := by
    have h := (mem_macaulayRows_iff s.rows.get (fun i => (m.degree (s.rows.get i)).degree)
      (fun i => homogeneous _ (List.get_mem ..)) hf).mpr ideal
    apply (show macaulayRows s.rows.get _ d ≤ below (K := K) rows col bound from ?_) h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,a,hd,rfl⟩
    obtain ⟨w,cw,rw'⟩ := gen _ (List.get_mem ..) a (by simpa using hd)
    exact Submodule.subset_span ⟨w,Nat.lt_succ_of_le (le_sup (f := idx) (mem_degSlice.mpr w.property.2.2)),rw'⟩
  have applyCrit := degree_complete_of_processed queue.2 d later idx
    (fun {u v} hu hv eq => by
      have h := column_inj C ((deg u).trans hu) ((deg v).trans hv) eq
      simpa using congrArg (fun t : Exp r => (t : Mono r)) h) mul C.coordinate
  have top := m.coeff_degree_ne_zero_iff.mpr nz
  obtain ⟨u,hu,dvd⟩ := applyCrit (fun i => (normal i).1) (fun i => (normal i).2) (by
    intro T hd edge he cap
    obtain ⟨p,hp,rfl⟩ := he
    obtain ⟨l,rh⟩ := endpoints p hp
    have le : pairLcm m p ≤ exponent T := fun j => by
      change mlcm (pairHeads m p).1 (pairHeads m p).2 j ≤ (exponent T : Mono r) j
      rw [coe_exponent]; exact cap j
    change halfRow m (pick (m.degree p.1)) _ - halfRow m (pick (m.degree p.2)) _ ∈ _
    rw [chosen l,chosen rh,half_lift p (one _ l) (one _ rh) le]
    apply lower ((deg T).trans hd)
    simpa [tsub_add_cancel_of_le le] using lowerMultiples_lift m Set.Subset.rfl
      (exponent T - pairLcm m p) (doneRep p hp))
    (m.degree f) ((exp_degree _).trans ht) f (by simpa [idx,SliceColumns.coordinate,C.atIndex _ ht] using top)
    (by
      intro k high
      cases h : C.read k with
      | none => simp [SliceColumns.coordinate,h]
      | some v =>
        obtain ⟨eq,dv⟩ := C.ofRead h
        have lt : C.index (m.degree f) < C.index v := by simpa [idx,eq] using high
        simpa [SliceColumns.coordinate,h] using m.coeff_eq_zero_of_lt (f := f) (C.ordered ht dv lt))
    bound inRows
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  exact ⟨g,hg,dvd⟩

/-- The selected minimum degree is complete after *one* matrix round, for
the ideal of the original echelon inputs. No per-round pair representations,
ideal equality, or exhausted-queue condition are assumed. -/
theorem MatrixRun.complete_selected_degree {s : RoundState r K} {L : List (MvPolynomial (Fin r) K)}
    (run : MatrixRun m L s) (B : MatrixRound m s d)
    (distinct : Set.InjOn m.degree {f | f ∈ L}) (one : ∀ f ∈ L, m.Monic f)
    (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (batch : (selectedEdges s d).Nonempty)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg)
    {f : MvPolynomial (Fin r) K} (hf : f.IsHomogeneous d) (nz : f ≠ 0)
    (ideal : f ∈ Ideal.span (Set.range L.get)) : ∃ g ∈ B.next.rows, m.degree g ≤ m.degree f := by
  have inv := (run.step B minimum batch).invariant distinct one hom
  exact ideal_degree_complete B.next B.columns inv.queue inv.resolved inv.endpoints inv.unique
    inv.monic inv.homogeneous (B.queue_above minimum) f hf nz (inv.ideal.symm ▸ ideal)

/-- Before selecting d, every lower degree is complete even if no batch was
ever scheduled in that degree. -/
theorem MatrixRun.complete_skipped_degree {s : RoundState r K} {L : List (MvPolynomial (Fin r) K)}
    (run : MatrixRun m L s) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (one : ∀ f ∈ L, m.Monic f) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (later : ∀ p ∈ s.queue, d < (mlcm p.1 p.2).deg)
    {f : MvPolynomial (Fin r) K} (hf : f.IsHomogeneous d) (nz : f ≠ 0)
    (ideal : f ∈ Ideal.span (Set.range L.get)) : ∃ g ∈ s.rows, m.degree g ≤ m.degree f := by
  have inv := run.invariant distinct one hom
  exact ideal_degree_complete s (SliceColumns.ofOrder m d) inv.queue inv.resolved inv.endpoints inv.unique
    inv.monic inv.homogeneous later f hf nz (inv.ideal.symm ▸ ideal)

/-- In the selected degree the new pivots are exactly those homogeneous
ideal heads that had no old head divisor at opening. -/
theorem MatrixRun.new_pivots {s : RoundState r K} {L : List (MvPolynomial (Fin r) K)}
    (run : MatrixRun m L s) (B : MatrixRound m s d)
    (distinct : Set.InjOn m.degree {f | f ∈ L}) (one : ∀ f ∈ L, m.Monic f)
    (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (batch : (selectedEdges s d).Nonempty)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg) {T : Exp r} (degree : T.degree = d) :
    (∃ g ∈ B.newRows, m.degree g = T) ↔
      (∃ f ∈ Ideal.span (Set.range L.get), f.IsHomogeneous d ∧ f ≠ 0 ∧ m.degree f = T) ∧
      ¬ ∃ g ∈ s.rows, m.degree g ≤ T := by
  classical
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨mem,fresh⟩ := List.mem_filter.mp hg
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    have inv := run.invariant distinct one hom
    have h := B.output_mem inv.homogeneous i
    exact ⟨⟨_,inv.ideal ▸ h.2,h.1,(B.monic i).ne_zero,rfl⟩,of_decide_eq_true fresh⟩
  · rintro ⟨⟨f,hi,hf,nz,rfl⟩,fresh⟩
    obtain ⟨g,hg,dvd⟩ := run.complete_selected_degree B distinct one hom batch minimum hf nz hi
    rcases List.mem_append.mp hg with old | new
    · exact (fresh ⟨g,old,dvd⟩).elim
    · refine ⟨g,new,?_⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp new).1
      by_contra ne
      have lt := SquareMQ.degree_lt_of_proper_divisor (v := (m.degree (B.out.get i) : Mono r))
        (g := (m.degree f : Mono r)) dvd (fun eq => ne (Finsupp.ext (congrFun eq)))
      rw [exp_degree,exp_degree,B.degree,degree] at lt
      exact lt.false

/-- Heads of homogeneous elements of the input ideal, in the exponent-vector
representation used by the staircase theorems. -/
def homogeneousHeads (m : MonomialOrder (Fin r)) (I : Ideal (MvPolynomial (Fin r) K)) : Set (Mono r) :=
  {u | ∃ f ∈ I, f.IsHomogeneous u.deg ∧ f ≠ 0 ∧ (m.degree f : Mono r) = u}

/-- An emitted head is a minimal generator. Conversely, a degree-d minimal
generator is emitted if it is not already among the input/earlier heads. -/
theorem MatrixRun.new_minimal {s : RoundState r K} {L : List (MvPolynomial (Fin r) K)}
    (run : MatrixRun m L s) (B : MatrixRound m s d)
    (distinct : Set.InjOn m.degree {f | f ∈ L}) (one : ∀ f ∈ L, m.Monic f)
    (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (batch : (selectedEdges s d).Nonempty)
    (minimum : ∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg) {u : Mono r} (degree : u.deg = d) :
    u ∈ headsOf m B.newRows ↔
      SquareMQ.Minimal (homogeneousHeads m (Ideal.span (Set.range L.get))) u ∧ u ∉ headsOf m s.rows := by
  let T := exponent u
  have hd : T.degree = d := by simpa [T] using (exp_degree (exponent u)).symm.trans (by simpa using degree)
  have piv := run.new_pivots B distinct one hom batch minimum hd
  have eqMem : u ∈ headsOf m B.newRows ↔ ∃ g ∈ B.newRows, m.degree g = T := by
    constructor
    · rintro h
      obtain ⟨g,hg,eq⟩ := List.mem_map.mp h
      exact ⟨g,hg,by simpa [T] using congrArg exponent eq⟩
    · rintro ⟨g,hg,eq⟩
      exact List.mem_map.mpr ⟨g,hg,by simpa [T] using congrArg (fun e : Exp r => (e : Mono r)) eq⟩
  rw [eqMem,piv]
  have inv := run.invariant distinct one hom
  constructor
  · rintro ⟨⟨f,hi,hf,nz,head⟩,fresh⟩
    have avoid {g} (hg : g ∈ s.rows) (dvd : (m.degree g : Mono r) ≤ u) : False :=
      fresh ⟨g,hg,fun j => (congrFun (coe_exponent u) j).symm ▸ dvd j⟩
    refine ⟨⟨⟨f,hi,degree ▸ hf,nz,by simpa [T] using congrArg (fun e : Exp r => (e : Mono r)) head⟩,?_⟩,?_⟩
    · rintro w ⟨g,gi,gh,gn,gw⟩ dvd
      by_contra ne
      have lt := SquareMQ.degree_lt_of_proper_divisor dvd ne
      obtain ⟨a,ha,div⟩ := run.complete_skipped_degree distinct one hom
        (fun p hp => lt.trans_le (degree ▸ minimum p hp)) gh gn gi
      exact avoid ha ((show (m.degree a : Mono r) ≤ m.degree g from div).trans (gw ▸ dvd))
    · rintro mem
      obtain ⟨g,hg,eq⟩ := List.mem_map.mp mem
      exact avoid hg eq.le
  · rintro ⟨⟨⟨f,fi,fh,fn,eq⟩,minimal⟩,missing⟩
    refine ⟨⟨f,fi,degree ▸ fh,fn,by simpa [T] using congrArg exponent eq⟩,?_⟩
    rintro ⟨g,hg,dvd⟩
    have gi : g ∈ Ideal.span (Set.range L.get) :=
      inv.ideal ▸ Ideal.subset_span (List.mem_iff_get.mp hg)
    have member : (m.degree g : Mono r) ∈ homogeneousHeads m (Ideal.span (Set.range L.get)) :=
      ⟨g,gi,(exp_degree _) ▸ inv.homogeneous g hg,(inv.monic g hg).ne_zero,rfl⟩
    have div : (m.degree g : Mono r) ≤ u := by simpa [T] using (show (m.degree g : Mono r) ≤ T from dvd)
    exact missing (List.mem_map.mpr ⟨g,hg,minimal _ member div⟩)

end F4Support.DegreeCompletion
