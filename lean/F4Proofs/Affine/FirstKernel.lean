import F4Proofs.Affine.OpeningKernel

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion Pairs

variable {K : Type*} [Field K] {r : ℕ}

theorem quadratic_input_echelon {m : MonomialOrder (Fin (r+1))}
    (H : Fin (r+1) → Poly K (r+1)) (quad : ∀ i, (H i).IsHomogeneous 2)
    (L : List (Poly K (r+1))) (one : ∀ f ∈ L, m.Monic f)
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H)) :
    (∀ g ∈ L, g.IsHomogeneous 2) ∧ ∀ g ∈ L, (m.degree g).degree = 2 := by
  have lin : Submodule.span K (Set.range L.get) ≤ homogeneousSubmodule _ _ 2 := by
    rw [inputs]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact quad i)
  have ihom (g) (hg : g ∈ L) : g.IsHomogeneous 2 :=
    lin (Submodule.subset_span (List.mem_iff_get.mp hg))
  have ideg (g) (hg : g ∈ L) : (m.degree g).degree = 2 := by
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using
      ihom g hg (m.coeff_degree_ne_zero_iff.mpr (one _ hg).ne_zero)
  exact ⟨ihom,ideg⟩

/-- In degrees preceding the first fall, a z-pivot would produce a nonzero
class killed by the injective next-degree map. Initial quadratic echelon
rows are treated separately using the zero certificate space below degree two. -/
theorem prefall_free_heads {m : MonomialOrder (Fin (r+1))}
    {F : Fin (r+1) → Poly K r} (A : ReturnHypotheses F) (hr : 2 ≤ r)
    (H : Fin (r+1) → Poly K (r+1)) (quad : ∀ i, (H i).IsHomogeneous 2)
    (spec : ∀ i, setLastOne (H i) = F i)
    {L : List (Poly K (r+1))} {s : RoundState (r+1) K}
    (run : MatrixRun m L s) (one : ∀ f ∈ L, m.Monic f)
    (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      v (Fin.last r) < u (Fin.last r) → m.toSyn u < m.toSyn v) :
    ∀ g ∈ s.rows, (m.degree g).degree ≤ (r+1)-(r+1)/2 → m.degree g (Fin.last r) = 0 := by
  classical
  obtain ⟨ihom,ideg⟩ := quadratic_input_echelon H quad L one inputs
  have hom (g) (hg : g ∈ L) : g.IsHomogeneous (m.degree g).degree := ideg _ hg ▸ ihom _ hg
  have ideals := ideal_eq_of_input_echelon inputs
  have early := (first_certificate_fall A hr).1
  induction run with
  | start =>
    intro g hg _
    by_contra! pos
    have nz := (one _ hg).ne_zero
    have fit := pivot_specializes_below (a := 1) order (ihom _ hg) nz (Nat.pos_of_ne_zero pos)
    have mem : g ∈ Ideal.span (Set.range H) :=
      ideals ▸ Ideal.subset_span (List.mem_iff_get.mp hg)
    obtain ⟨c,hc,eq⟩ := early 1 (by omega) _ fit (dehomogenize_certificate H F quad spec (ihom _ hg) mem)
    have allzero (i) : c i = 0 := (hc i).resolve_right (by omega)
    apply nz
    apply setLastOne_zero (ihom _ hg)
    simpa [allzero] using eq.symm
  | @step state d history B minimum selected ih =>
    intro g hg bound
    rcases List.mem_append.mp hg with prev | added
    · exact ih g prev bound
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp added).1
    by_contra! pos
    have mon := B.monic i
    have hdeg := B.degree i
    have hhom := (B.output_mem (history.invariant distinct one hom).homogeneous i).1
    have minimal := ((history.new_minimal B distinct one hom selected minimum ((exp_degree _).trans hdeg)).mp
      (List.mem_map.mpr ⟨_,added,rfl⟩)).1
    rw [ideals] at minimal
    cases d with
    | zero =>
      have hz := (Finsupp.degree_eq_zero_iff _).mp hdeg
      exact pos (DFunLike.congr_fun hz (Fin.last r))
    | succ b =>
      have fit := pivot_specializes_below order hhom mon.ne_zero (Nat.pos_of_ne_zero pos)
      have hi := (B.output_mem (history.invariant distinct one hom).homogeneous i).2
      have eI := (history.invariant distinct one hom).ideal.trans ideals
      have cert := early b (by omega) _ fit (dehomogenize_certificate H F quad spec hhom (eI ▸ hi))
      have li := minimal_pivot_classes_independent (a := b) H F quad spec
        (fun _ : Unit => B.out.get i) (fun _ => mon) (fun _ => hhom)
        (fun _ _ _ => Subsingleton.elim ..) (fun _ => minimal)
      exact li.ne_zero () ((Submodule.Quotient.mk_eq_zero _).mpr cert)

/-- The actual extracted opening classes give the multiplication kernel at
the predicted first fall. The only graded-algebra inputs are the existing
return hypotheses. -/
theorem first_opening_kernel {m : MonomialOrder (Fin (r+1))}
    {F : Fin (r+1) → Poly K r} (A : ReturnHypotheses F) (hr : 2 ≤ r)
    (H : Fin (r+1) → Poly K (r+1)) (quad : ∀ i, (H i).IsHomogeneous 2)
    (spec : ∀ i, setLastOne (H i) = F i)
    {L : List (Poly K (r+1))} {s : RoundState (r+1) K}
    (run : MatrixRun m L s) (one : ∀ f ∈ L, m.Monic f)
    (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      v (Fin.last r) < u (Fin.last r) → m.toSyn u < m.toSyn v)
    (B : MatrixRound m s ((r+1)-(r+1)/2+1))
    (selected : (selectedEdges s ((r+1)-(r+1)/2+1)).Nonempty)
    (minimum : ∀ e ∈ s.queue, (r+1)-(r+1)/2+1 ≤ (mlcm e.1 e.2).deg) :
    let a := (r+1)-(r+1)/2
    rowClasses F a (openingRows a B.newRows) (openingRows_fit a B.newRows) = LinearMap.ker (nextZ F a) := by
  obtain ⟨ihom,ideg⟩ := quadratic_input_echelon H quad L one inputs
  apply opening_kernel_eq H quad spec run (fun g hg => ideg g hg ▸ ihom g hg) one distinct inputs B minimum _ order
  intro g hg
  apply prefall_free_heads A hr H quad spec run one distinct inputs order g hg
  rcases run.older_degrees g hg with input | earlier
  · rw [ideg g input]; omega
  · obtain ⟨e,he⟩ := selected
    obtain ⟨pend,deg⟩ := mem_filter.mp he
    have := earlier e pend
    omega

/-- The number of actual retained affine degree drops is the Hilbert-layer
difference. Distinct echelon rows are counted before any quotient operation. -/
theorem first_opening_count {m : MonomialOrder (Fin (r+1))}
    {F : Fin (r+1) → Poly K r} (A : ReturnHypotheses F) (hr : 2 ≤ r)
    (H : Fin (r+1) → Poly K (r+1)) (quad : ∀ i, (H i).IsHomogeneous 2)
    (spec : ∀ i, setLastOne (H i) = F i)
    {L : List (Poly K (r+1))} {s : RoundState (r+1) K}
    (run : MatrixRun m L s) (one : ∀ f ∈ L, m.Monic f)
    (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      v (Fin.last r) < u (Fin.last r) → m.toSyn u < m.toSyn v)
    (B : MatrixRound m s ((r+1)-(r+1)/2+1))
    (selected : (selectedEdges s ((r+1)-(r+1)/2+1)).Nonempty)
    (minimum : ∀ e ∈ s.queue, (r+1)-(r+1)/2+1 ≤ (mlcm e.1 e.2).deg) :
    (openingRows ((r+1)-(r+1)/2) B.newRows).length = layer (r+1) ((r+1)/2) := by
  classical
  let a := (r+1)-(r+1)/2
  let rows := openingRows a B.newRows
  let D := B.newRows.filter (fun g => decide ((setLastOne g).totalDegree ≤ a))
  have len : rows.length = D.length := by simp [rows,D,openingRows,List.filter_map,Function.comp_def]
  obtain ⟨ihom,ideg⟩ := quadratic_input_echelon H quad L one inputs
  have hom (g) (hg : g ∈ L) : g.IsHomogeneous (m.degree g).degree := ideg _ hg ▸ ihom _ hg
  have mem (i : Fin D.length) : D.get i ∈ B.newRows := (List.mem_filter.mp (List.get_mem D i)).1
  have fits (i : Fin D.length) : (setLastOne (D.get i)).totalDegree ≤ a :=
    of_decide_eq_true (List.mem_filter.mp (List.get_mem D i)).2
  have nd : B.out.Nodup := List.nodup_iff_injective_get.mpr
    (fun _ _ eq => B.distinct (congrArg (fun g => B.columns.index (m.degree g)) eq))
  have inj : Function.Injective (fun i : Fin D.length => m.degree (D.get i)) := by
    intro i j eq
    obtain ⟨x,hx⟩ := List.mem_iff_get.mp (List.mem_filter.mp (mem i)).1
    obtain ⟨y,hy⟩ := List.mem_iff_get.mp (List.mem_filter.mp (mem j)).1
    change m.degree (D.get i) = m.degree (D.get j) at eq
    rw [← hx,← hy] at eq
    have equal := congrArg B.out.get (B.distinct (congrArg B.columns.index eq))
    have ndD : D.Nodup := (nd.filter _).filter _
    exact ndD.get_inj_iff.mp (hx.symm.trans (equal.trans hy))
  have lower := opening_rank_lower H quad spec run hom one distinct inputs B selected minimum D.get mem inj fits
  let R := rowClasses F a rows (openingRows_fit a B.newRows)
  have low : rows.length ≤ Module.finrank K R := by simpa only [len,Fintype.card_fin] using lower
  have high : Module.finrank K R ≤ rows.length := by
    unfold R rowClasses
    simpa only [Fintype.card_fin,Set.finrank] using (finrank_range_le_card (R := K) (fun i : Fin rows.length =>
      atDegree F a (rows.get i) (openingRows_fit a B.newRows _ (List.get_mem ..))))
  have eq : R = LinearMap.ker (nextZ F a) := first_opening_kernel A hr H quad spec run one distinct inputs order B selected minimum
  have size := upper_kernel_size A a (by dsimp [a]; omega) (by dsimp [a]; omega)
  change rows.length = _
  rw [le_antisymm low high,eq,size]
  congr 1
  dsimp [a]
  omega

/-- With no selected edges, symbolic preprocessing has no seed or descendants.
The empty echelon matrix is the degree slice returned by this selection. -/
private noncomputable def emptyRound {m : MonomialOrder (Fin r)} {s : RoundState r K} {d : ℕ}
    (empty : ¬ (selectedEdges s d).Nonempty) : MatrixRound m s d := by
  classical
  have seeds : pairSeeds m (selectedRows m s d) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨p,h,_⟩
    exact empty ⟨_,h.2.2⟩
  have mat : matrixRows m s.rows.get (pairSeeds m (selectedRows m s d)) = ∅ := by
    rw [seeds]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ (h | ⟨T,pr,_⟩)
    · exact h
    · unfold presentColumn at pr
      generalize he : (T : Mono r) = u at pr
      clear he
      induction pr with
      | seed h => obtain ⟨f,h,_⟩ := h; exact h
      | reduce _ _ _ _ ih => exact ih
  refine ⟨SliceColumns.ofOrder m d,[],fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,0,fun i => Fin.elim0 i,?_⟩
  simp [below,mat]

/-- At a queue boundary before the predicted fall, the next selected degree
cannot jump past the fall or terminate. Otherwise the zero matrix would
span a nonzero multiplication kernel. -/
theorem first_degree_pending {m : MonomialOrder (Fin (r+1))}
    {F : Fin (r+1) → Poly K r} (A : ReturnHypotheses F) (hr : 2 ≤ r)
    (H : Fin (r+1) → Poly K (r+1)) (quad : ∀ i, (H i).IsHomogeneous 2)
    (spec : ∀ i, setLastOne (H i) = F i)
    {L : List (Poly K (r+1))} {s : RoundState (r+1) K}
    (run : MatrixRun m L s) (one : ∀ f ∈ L, m.Monic f)
    (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      v (Fin.last r) < u (Fin.last r) → m.toSyn u < m.toSyn v)
    (old : ∀ g ∈ s.rows, (m.degree g).degree ≤ (r+1)-(r+1)/2)
    (minimum : ∀ e ∈ s.queue, (r+1)-(r+1)/2+1 ≤ (mlcm e.1 e.2).deg) :
    (selectedEdges s ((r+1)-(r+1)/2+1)).Nonempty := by
  classical
  by_contra empty
  let a := (r+1)-(r+1)/2
  let B := emptyRound (m := m) empty
  obtain ⟨ihom,ideg⟩ := quadratic_input_echelon H quad L one inputs
  have free := fun g hg => prefall_free_heads A hr H quad spec run one distinct inputs order g hg (old g hg)
  have eq := opening_kernel_eq H quad spec run (fun g hg => ideg g hg ▸ ihom g hg) one distinct
    inputs B minimum free order
  have bot : LinearMap.ker (nextZ F a) = ⊥ := by
    rw [← eq]
    unfold rowClasses
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_⟩
    exact Fin.elim0 j
  obtain ⟨p,fit,cert,early⟩ := (first_certificate_fall A hr).2
  have mem : atDegree F a p fit ∈ LinearMap.ker (nextZ F a) := by
    change liftDegree F _ (atDegree F a p fit) = 0
    rw [liftDegree_atDegree,atDegree_zero_iff]
    exact cert
  rw [bot,Submodule.mem_bot,atDegree_zero_iff] at mem
  exact early a le_rfl mem

end F4Support.AffineReturns
