import F4Proofs.Affine.OpeningIndependence

namespace F4Support.AffineReturns
open MvPolynomial Finset DegreeCompletion SquareMQ Mono Pairs
variable {K : Type*} [Field K] {r : ℕ}

/-- The single comparison used in the opening proof follows from agreement
with the project's grevlex order on equal-degree exponents. -/
theorem last_priority_of_grevlex {m : MonomialOrder (Fin (r+1))}
    (grevlex : ∀ u v : Exp (r+1), u.degree = v.degree →
      Mono.dlt u v → m.toSyn u < m.toSyn v)
    (u v : Exp (r+1)) (degree : u.degree = v.degree) (last : v (Fin.last r) < u (Fin.last r)) :
    m.toSyn u < m.toSyn v := by
  apply grevlex u v degree
  refine ⟨r,?_,?_⟩
  · have suffix (w : Mono (r+1)) : w.suffix r = w (Fin.last r) := by
      rw [suffix_succ _ (Nat.lt_succ_self r),suffix_of_le _ le_rfl,add_zero]
      rfl
    rw [suffix,suffix]
    exact last
  · intro j hj
    rw [suffix_of_le _ hj,suffix_of_le _ hj]

/-- In a homogeneous slice grevlex gives priority to smaller last-variable
exponents. Thus a pivot involving z has only degree-drop terms at z=1. -/
theorem pivot_specializes_below {m : MonomialOrder (Fin (r+1))} {a : ℕ}
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      v (Fin.last r) < u (Fin.last r) → m.toSyn u < m.toSyn v)
    {p : Poly K (r+1)} (hp : p.IsHomogeneous (a+1)) (nz : p ≠ 0)
    (last : 0 < m.degree p (Fin.last r)) : (setLastOne p).totalDegree ≤ a := by
  classical
  have hd {v} (hv : v ∈ p.support) : Finsupp.degree v = a+1 := by
    simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using hp (mem_support_iff.mp hv)
  apply (mem_restrictTotalDegree _ _ _).mp
  rw [p.as_sum,map_sum]
  apply Submodule.sum_mem
  intro u hu
  rw [setLastOne_monomial]
  apply (mem_restrictTotalDegree _ _ _).mpr
  have le : m.degree p (Fin.last r) ≤ u (Fin.last r) := by
    by_contra! lt
    exact (m.le_degree hu).not_gt (order _ _ ((hd (m.degree_mem_support nz)).trans (hd hu).symm) lt)
  have sum := (exp_degree u).trans (hd hu)
  change (∑ j, u j) = a+1 at sum
  rw [Fin.sum_univ_castSucc] at sum
  have deg : (dropExp u).degree = ∑ j : Fin r, u j.castSucc := (exp_degree _).symm
  exact (totalDegree_monomial_le _ _).trans (show (dropExp u).degree ≤ a by omega)

/-- Rank lower bound from any family of distinct new pivots that specialize
to degree drops. No almost-revlex hypothesis or independence in the
certificate quotient is needed. -/
theorem opening_rank_lower {m : MonomialOrder (Fin (r+1))} {a : ℕ}
    {F : Fin (r+1) → Poly K r} (H : Fin (r+1) → Poly K (r+1))
    (quad : ∀ i, (H i).IsHomogeneous 2) (spec : ∀ i, setLastOne (H i) = F i)
    {L : List (Poly K (r+1))} {state : RoundState (r+1) K}
    (run : MatrixRun m L state) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (one : ∀ f ∈ L, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    (B : MatrixRound m state (a+1)) (sel : (selectedEdges state (a+1)).Nonempty)
    (minimum : ∀ e ∈ state.queue, a+1 ≤ (mlcm e.1 e.2).deg)
    {ι : Type*} [Fintype ι] (v : ι → Poly K (r+1)) (mem : ∀ i, v i ∈ B.newRows)
    (inj : Function.Injective (fun i => m.degree (v i)))
    (fit : ∀ i, (setLastOne (v i)).totalDegree ≤ a) :
    Fintype.card ι ≤ Module.finrank K (rowClasses F a (openingRows a B.newRows) (openingRows_fit a B.newRows)) := by
  classical
  have out (i) := List.mem_iff_get.mp (List.mem_filter.mp (mem i)).1
  choose ix e using out
  have monic (i) : m.Monic (v i) := e i ▸ B.monic (ix i)
  have hdr (i) : Mono.deg (m.degree (v i) : Mono (r+1)) = a+1 := by
    rw [exp_degree,← e i,B.degree]
  have hc := (run.invariant distinct one hom).homogeneous
  have hv (i) : (v i).IsHomogeneous (a+1) := e i ▸ (B.output_mem hc (ix i)).1
  have minimal (i) := ((run.new_minimal B distinct one hom sel minimum (hdr i)).mp
    (List.mem_map.mpr ⟨v i,mem i,rfl⟩)).1
  have ideals := ideal_eq_of_input_echelon inputs
  have li := minimal_pivot_classes_independent H F quad spec v monic hv inj (ideals ▸ minimal)
  let w := fun i => atDegree F a (setLastOne (v i)) (fit i)
  have indep : LinearIndependent K w := LinearIndependent.of_comp (piece F a).subtype li
  rw [← finrank_span_eq_card indep]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hin : setLastOne (v i) ∈ openingRows a B.newRows :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem i,rfl⟩,decide_eq_true (fit i)⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hin
  apply Submodule.subset_span
  exact ⟨j,Subtype.ext (congrArg (certificates F a).mkQ hj)⟩

private theorem positive_of_fit {m : MonomialOrder (Fin (r+1))} {a : ℕ} {p : Poly K (r+1)}
    (hp : p.IsHomogeneous (a+1)) (nz : p ≠ 0) (fit : (setLastOne p).totalDegree ≤ a) :
    0 < m.degree p (Fin.last r) := by
  obtain ⟨w,hw,ew⟩ := exists_homogeneous_lift (setLastOne p) a fit
  let z : Poly K (r+1) := X (Fin.last r)
  have zh : (z*w).IsHomogeneous (a+1) := by simpa [Nat.add_comm] using (isHomogeneous_X K (Fin.last r)).mul hw
  have lift : p = z*w := by
    apply sub_eq_zero.mp
    have diff : p-z*w ∈ homogeneousSubmodule (Fin (r+1)) K (a+1) := Submodule.sub_mem _ hp zh
    apply setLastOne_zero diff
    have ez : setLastOne z = (1 : Poly K r) := by simp [z,setLastOne]
    rw [map_sub,map_mul,ez,one_mul,ew,sub_self]
  have wn : w ≠ 0 := fun h => nz (by simp [lift,h])
  rw [lift,m.degree_mul (X_ne_zero _) wn,m.degree_X]
  simp

/-- At a degree opening with all previous heads free of z, reduction of any
kernel representative uses certified old multiples and retained degree-drop
rows. This proves surjectivity onto the kernel without a staircase hypothesis. -/
theorem opening_kernel_eq {m : MonomialOrder (Fin (r+1))} {a : ℕ}
    {F : Fin (r+1) → Poly K r} (H : Fin (r+1) → Poly K (r+1))
    (quad : ∀ i, (H i).IsHomogeneous 2) (spec : ∀ i, setLastOne (H i) = F i)
    {L : List (Poly K (r+1))} {state : RoundState (r+1) K}
    (run : MatrixRun m L state) (hom : ∀ f ∈ L, f.IsHomogeneous (m.degree f).degree)
    (one : ∀ f ∈ L, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ L})
    (inputs : Submodule.span K (Set.range L.get) = Submodule.span K (Set.range H))
    (B : MatrixRound m state (a+1)) 
    (minimum : ∀ e ∈ state.queue, a+1 ≤ (mlcm e.1 e.2).deg)
    (free : ∀ g ∈ state.rows, m.degree g (Fin.last r) = 0)
    (order : ∀ u v : Exp (r+1), u.degree = v.degree →
      v (Fin.last r) < u (Fin.last r) → m.toSyn u < m.toSyn v) :
    rowClasses F a (openingRows a B.newRows) (openingRows_fit a B.newRows) =
      LinearMap.ker (nextZ F a) := by
  classical
  apply le_antisymm (extracted_opening_in_kernel H quad spec run hom one distinct inputs B)
  let R := rowClasses F a (openingRows a B.newRows) (openingRows_fit a B.newRows)
  let W := (R.map (piece F a).subtype).comap (certificates F a).mkQ
  let I := Ideal.span (Set.range H)
  have ideals := ideal_eq_of_input_echelon inputs
  have before := run.invariant distinct one hom
  have nextMon := (B.preserves before.monic before.resolved).1
  have nextIdeal := (B.ideal_eq before.homogeneous).trans before.ideal
  have nextHom (g) (hg : g ∈ B.next.rows) : g.IsHomogeneous (m.degree g).degree := by
    rcases List.mem_append.mp hg with old | new
    · exact before.homogeneous _ old
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp new).1
      rw [B.degree i]
      exact (B.output_mem before.homogeneous i).1
  have reduce (p : Poly K (r+1)) (hi : p ∈ I) (hp : p.IsHomogeneous (a+1))
      (fit : (setLastOne p).totalDegree ≤ a) : setLastOne p ∈ W := by
    induction he : m.toSyn (m.degree p) using WellFoundedLT.induction generalizing p with
    | ind t ih =>
      by_cases zero : p = 0
      · simp [zero]
      have pos := positive_of_fit (m := m) hp zero fit
      have cover : ∃ g ∈ B.next.rows, m.degree g ≤ m.degree p := by
        by_cases sel : (selectedEdges state (a+1)).Nonempty
        · exact run.complete_selected_degree B distinct one hom sel minimum hp zero (ideals.symm ▸ hi)
        · obtain ⟨g,hg,dvd⟩ := run.complete_skipped_degree distinct one hom (fun e he =>
            lt_of_le_of_ne (minimum e he) (fun eq => sel ⟨e,mem_filter.mpr ⟨he,eq.symm⟩⟩))
            hp zero (ideals.symm ▸ hi)
          exact ⟨g,List.mem_append_left _ hg,dvd⟩
      obtain ⟨g,hg,dvd⟩ := cover
      let T := m.degree p
      let q := T - m.degree g
      let b := halfRow m g T
      have gt : q + m.degree g = T := tsub_add_cancel_of_le dvd
      have ⟨bh,bm⟩ := half_head m (nextMon _ hg) dvd
      have td : T.degree = a+1 := by
        simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using hp (m.coeff_degree_ne_zero_iff.mpr zero)
      have gh := nextHom _ hg
      have gi : g ∈ I := by
        unfold I
        rw [← ideals,← nextIdeal]
        exact Ideal.subset_span (List.mem_iff_get.mp hg)
      have bi : b ∈ I := Ideal.mul_mem_left _ _ gi
      have bHom : b.IsHomogeneous (a+1) := by
        have dg := congrArg Finsupp.degree gt
        rw [map_add,td] at dg
        exact dg ▸ (isHomogeneous_monomial (1 : K) (rfl : q.degree = _)).mul gh
      have bFit := pivot_specializes_below (m := m) order bHom bm.ne_zero (bh ▸ pos)
      have bw : setLastOne b ∈ W := by
        rcases List.mem_append.mp hg with old | new
        · let z := Finsupp.single (Fin.last r) 1
          have tail : z ≤ q := by
            intro i
            by_cases eq : i = Fin.last r
            · subst i
              change Finsupp.single (Fin.last r) 1 _ ≤ T _ - m.degree g _
              simp [T,free _ old]; omega
            · simp [z,Finsupp.single_eq_of_ne eq]
          let c := monomial (q-z) (1 : K) * g
          have split : z + (q-z) = q := add_tsub_cancel_of_le tail
          have dg := congrArg Finsupp.degree split
          have dz : z.degree = 1 := by simp [z]
          rw [map_add,dz] at dg
          have tg := congrArg Finsupp.degree gt
          rw [map_add,td] at tg
          have ch : c.IsHomogeneous a := (show (q-z).degree + (m.degree g).degree = a by omega) ▸
            (isHomogeneous_monomial (1 : K) (rfl : (q-z).degree = _)).mul gh
          have cz : b = X (Fin.last r) * c := by
            change monomial q 1 * g = monomial z 1 * (monomial (q-z) 1 * g)
            rw [← mul_assoc,monomial_mul,one_mul,split]
          have same : setLastOne b = setLastOne c := by rw [cz,map_mul]; simp [setLastOne]
          have cert := dehomogenize_certificate H F quad spec ch (Ideal.mul_mem_left _ _ gi)
          change (certificates F a).mkQ (setLastOne b) ∈ R.map _
          rw [same,show (certificates F a).mkQ (setLastOne c) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr cert]
          exact Submodule.zero_mem _
        · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp new).1
          have hgd : (m.degree (B.out.get i)).degree = a+1 := B.degree i
          have degrees := congrArg Finsupp.degree gt
          rw [map_add,hgd,td] at degrees
          have qzero : q = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
          have bg : b = B.out.get i := by change monomial q 1 * _ = _; simp [qzero]
          have mem : setLastOne b ∈ openingRows a B.newRows :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,new,by rw [bg]⟩,decide_eq_true bFit⟩
          obtain ⟨j,ej⟩ := List.mem_iff_get.mp mem
          refine ⟨atDegree F a (setLastOne b) bFit,?_,rfl⟩
          apply Submodule.subset_span
          exact ⟨j,Subtype.ext (congrArg (certificates F a).mkQ ej)⟩
      let rest := p - m.leadingCoeff p • b
      have sub : rest = m.sPolynomial p b := by
        rw [m.sPolynomial_def,bh,bm.leadingCoeff_eq_one]
        simp [rest,smul_eq_C_mul]
      have rw' : setLastOne rest ∈ W := by
        by_cases rz : rest = 0
        · simp [rz]
        have lt := m.sPolynomial_lt_of_degree_ne_zero_of_degree_eq bh.symm (sub ▸ rz)
        rw [← sub,he] at lt
        have rh : rest ∈ homogeneousSubmodule (Fin (r+1)) K (a+1) :=
          Submodule.sub_mem _ hp ((homogeneousSubmodule _ _ _).smul_mem _ bHom)
        apply ih _ lt rest (I.sub_mem hi ((I.restrictScalars K).smul_mem _ bi))
          rh _ rfl
        change (setLastOne (p - m.leadingCoeff p • b)).totalDegree ≤ a
        rw [map_sub,map_smul]
        apply (mem_restrictTotalDegree _ _ _).mp
        exact Submodule.sub_mem _ ((mem_restrictTotalDegree _ _ _).mpr fit)
          (Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).mpr bFit))
      have add := W.add_mem rw' (W.smul_mem (m.leadingCoeff p) bw)
      simpa only [rest,map_sub,map_smul,sub_add_cancel] using add
  rintro ⟨_,p,hp,rfl⟩ hk
  have fit := (mem_restrictTotalDegree _ _ _).mp hp
  change liftDegree F _ (atDegree F a p fit) = 0 at hk
  rw [liftDegree_atDegree,atDegree_zero_iff] at hk
  obtain ⟨v,vi,vh,ev⟩ := (certificate_iff_homogeneous_relation H F quad spec p _).mp hk
  obtain ⟨w,hw,eq⟩ := reduce v vi vh (ev ▸ fit)
  change atDegree F a p fit ∈ R
  exact (show w = atDegree F a p fit from Subtype.ext (eq.trans (congrArg (certificates F a).mkQ ev))) ▸ hw

end F4Support.AffineReturns
