import F4Proofs.Affine.SquareBatchBudget
import F4Proofs.Affine.SquareReplayTails

namespace F4Support.AffineReturns.SquareReplay

open MvPolynomial DegreeCompletion SparseRow SquareMQ Mono Pairs Finset
open scoped Classical

variable {r d : ℕ} {K : Type*} [Field K] {m : MonomialOrder (Fin r)}
  {a : RoundState r K} {I : Ideal (Poly K r)} {J : Set (Mono r)}

/-- The original left half is the actual first-divisor reducer. The right
half is precisely the variable multiple charged to this selected edge. -/
theorem BatchOpening.pair_halves (O : BatchOpening J (headsOf m a.rows) (selectedEdges a d) d)
    (B : SymbolicBatch m a.rows.get I (pairSeeds m (selectedRows m a d)) d)
    (one : ∀ f ∈ a.rows, m.Monic f) (distinct : Set.InjOn m.degree {f | f ∈ a.rows})
    {p : PolyPair r K} (hp : p ∈ selectedRows m a d) :
    let e : ↥(selectedEdges a d) := ⟨pairHeads m p,hp.2.2⟩
    (pairLcm m p,halfRow m p.1 (pairLcm m p)) ∈ B.reducers ∧
    halfRow m p.2 (pairLcm m p) = X (multiplier O e) * p.2 := by
  intro e
  have shape := (half_spec O e).2.2.2
  have cofactor : pairLcm m p - m.degree p.2 = Finsupp.single (multiplier O e) 1 := by
    ext j
    have eq := congrFun shape j
    change (pairLcm m p) j = m.degree p.2 j + (if j = multiplier O e then 1 else 0) at eq
    rw [Finsupp.tsub_apply,eq]
    by_cases same : j = multiplier O e <;> simp [same]
  refine ⟨(B.reducer_iff _ _).mpr ?_,by simp only [halfRow,cofactor,X]⟩
  have monic := (half_head m (one _ hp.1) (le_sup_left : m.degree p.1 ≤ pairLcm m p))
  have pivotMem := m.degree_mem_support monic.2.ne_zero
  rw [monic.1] at pivotMem
  have present : presentColumn m a.rows.get (pairSeeds m (selectedRows m a d)) (pairLcm m p) :=
    .seed ⟨halfRow m p.1 (pairLcm m p), ⟨p,hp,Or.inl rfl⟩,pairLcm m p,
      pivotMem,rfl⟩
  obtain ⟨i,eq,first⟩ := O.first _ e.property
  let j : Fin a.rows.length := ⟨i.val, by simpa [headsOf] using i.isLt⟩
  have headEq : m.degree (a.rows.get j) = m.degree p.1 := by
    exact Finsupp.ext (fun h => congrFun (by simpa [headsOf,List.get_eq_getElem,j,e,pairHeads] using eq :
      (m.degree (a.rows.get j) : Mono r) = m.degree p.1) h)
  have same := distinct (List.get_mem a.rows j) hp.1 headEq
  refine ⟨present,j,headEq ▸ le_sup_left,?_,by rw [same]⟩
  intro t lt dvd
  let b : Fin (headsOf m a.rows).length := ⟨t.val,by simp [headsOf]⟩
  apply first b (show b.val < i.val from lt)
  intro x
  simpa [headsOf,List.get_eq_getElem,b,e,pairHeads,pairLcm,mlcm] using dvd x

/-- Use the actual recursive column set of either symbolic stage to
discharge the column-path premise of the sparse work bound. -/
theorem BatchOpening.column_paths {n : ℕ} {m : MonomialOrder (Fin (n+1))}
    {a : RoundState (n+1) K} {I : Ideal (Poly K (n+1))} {J : Set (Mono (n+1))}
    (O : BatchOpening J (headsOf m a.rows) (selectedEdges a d) d)
    (B : SymbolicBatch m a.rows.get I (pairSeeds m (selectedRows m a d)) d)
    (terms : ∀ f ∈ a.rows, ∀ t ∈ f.support, RowTerm J (m.degree f) t) :
    ∀ u ∈ B.cols, AffinePath J d u := by
  intro u hu
  apply matrix_column_path a _ terms (fun p hp => O.seed hp.2.2) ((B.present _).mp hu)
  intro f hf
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (show (m.degree f : Mono (n+1)) ∈ headsOf m a.rows from
    List.mem_map.mpr ⟨f,hf,rfl⟩)
  exact eq ▸ O.ordered.minimal i


theorem quadratic_term (hJ : SquareStaircase J) (f : Poly K r)
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp r, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    (deg : f.totalDegree ≤ 2) {t} (ht : t ∈ f.support) : RowTerm J (m.degree f) t := by
  have nz : f ≠ 0 := by rintro rfl; simp at ht
  have top := highest_degree m graded f nz
  have le : t.degree ≤ (m.degree f).degree := (le_totalDegree ht).trans_eq top.symm
  by_cases same : t = m.degree f
  · exact Or.inl (Or.inl (congrArg (fun a : Exp r => (a : Mono r)) same))
  by_cases eq : t.degree = (m.degree f).degree
  · have lt := lt_of_le_of_ne (m.le_degree ht) (fun h => same (m.toSyn.injective h))
    refine Or.inl (Or.inr ⟨(exp_degree _).trans (eq.trans (exp_degree _).symm),grevlex _ _ eq lt,?_⟩)
    by_cases mem : (t : Mono r) ∈ J
    · refine Or.inr ⟨mem,fun w hw dvd => ?_⟩
      by_contra ne
      have below := degree_lt_of_proper_divisor dvd ne
      have two := ideal_degree_two hJ hw
      have td := exp_degree t
      omega
    · exact Or.inl mem
  · have lt := lt_of_le_of_ne le eq
    refine Or.inr ⟨(exp_degree _).trans_lt (lt.trans_eq (exp_degree _).symm),fun hin => ?_⟩
    have two := ideal_degree_two hJ hin
    have td := exp_degree t
    omega

/-- Every polynomial emitted by the actual pruned replay satisfies the same
support invariant needed at the next opening. -/
theorem Learned.emitted_terms {h : RoundState r K} {L : List (Poly K r)} (R : Learned m h d)
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp r, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    (M : Matches a h) (input : Input m I L) (run : MatrixRun m L h)
    (minimum : ∀ e ∈ h.queue, d ≤ (mlcm e.1 e.2).deg)
    (B : SymbolicBatch m a.rows.get I (pairSeeds m (selectedRows m a d)) d)
    (out : List (Poly K r)) (next : Matches (advance m a d out) R.matrix.next)
    (output : let raw := R.targets.map fun t => t.row m a.rows
              let cols := univ.biUnion fun i : Fin raw.length => (raw.get i).support
              out = ResidualEchelon.extract m (raw.map (sweep (prune B.reducers cols)))) :
    ∀ f ∈ out, ∀ t ∈ f.support, RowTerm (homogeneousHeads m (Ideal.span (Set.range L.get))) (m.degree f) t := by
  have tops : out.map highest = R.matrix.newRows := by
    have eq := next.rows
    change (a.rows ++ out).map highest = h.rows ++ R.matrix.newRows at eq
    rw [List.map_append,M.rows] at eq
    exact List.append_cancel_left eq
  have nz (f) (hf : f ∈ a.rows) : f ≠ 0 := by
    have one := (run.invariant input.distinct input.monic input.hom).monic (highest f)
      (M.rows ▸ List.mem_map_of_mem hf)
    rintro rfl
    exact one.ne_zero (by simp [highest])
  let raw := R.targets.map (fun t => t.row m a.rows)
  have seeds (f) (hf : f ∈ raw) : f ∈ pairSeeds m (selectedRows m a d) := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact Target.Valid.affine_seed graded M (R.valid t ht) nz
  have full : out = ResidualEchelon.extract m (raw.map (sweep B.reducers)) := by
    rw [output]
    apply congrArg (ResidualEchelon.extract m)
    apply List.map_congr_left
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact sweep_prune _ _ (fun t ht => mem_biUnion.mpr ⟨i,mem_univ _,ht⟩)
  have newTerms (f) (hf : f ∈ out) : ∀ t ∈ f.support, RowTerm
      (homogeneousHeads m (Ideal.span (Set.range L.get))) (m.degree f) t := by
    have topMem : highest f ∈ R.matrix.newRows := tops ▸ List.mem_map_of_mem hf
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_filter.mp topMem).1
    have deg := R.matrix.degree i
    rw [hi,head_top graded] at deg
    intro t ht
    exact extracted_rowTerm graded grevlex M input run minimum B raw seeds (full ▸ hf) deg ht
  exact newTerms

private theorem replay_with_terms (A₀ : List (Poly K r)) (init : ∀ f ∈ A₀, f ∈ I)
    (input : Input m I (A₀.map highest)) {h : RoundState r K}
    (trace : LearnedRun m (A₀.map highest) h)
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp r, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    (start : ∀ f ∈ A₀, ∀ t ∈ f.support, RowTerm
      (homogeneousHeads m (Ideal.span (Set.range (A₀.map highest).get))) (m.degree f) t) :
    ∃ a, Replayed m I A₀ a h ∧ Matches a h ∧ (∀ f ∈ a.rows, f ∈ I) ∧ MatrixRun m (A₀.map highest) h ∧
      ∀ f ∈ a.rows, ∀ t ∈ f.support, RowTerm
        (homogeneousHeads m (Ideal.span (Set.range (A₀.map highest).get))) (m.degree f) t := by
  induction trace with
  | start => exact ⟨_,.start,matches_initial graded A₀,init,.start,start⟩
  | @step h d prev R minimum active ih =>
    obtain ⟨a,hist,M,inside,run,oldTerms⟩ := ih
    obtain ⟨out,next,mem,B,output⟩ := R.replay graded M input run minimum inside
    have newTerms := R.emitted_terms graded grevlex M input run minimum B out next output
    refine ⟨advance m a d out,?_,next,fun f hf =>
      (List.mem_append.mp hf).elim (inside f) (mem f),run.step R.matrix minimum active,?_⟩
    · rw [output]; exact hist.step R B
    · intro f hf
      exact (List.mem_append.mp hf).elim (oldTerms f) (newTerms f)

/-- Both coefficient stages meet the row-support invariant throughout a
finite trace, starting at the original quadratic input echelon. -/
theorem quadratic_replay_terms (F : List (Poly K r)) (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K r) (F.map (homogeneousComponent 2)))
    (graded : ∀ u v : Exp r, u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp r, u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    {h : RoundState r K} (trace : LearnedRun m (ResidualEchelon.extract m (F.map (homogeneousComponent 2))) h) :
    let L := ResidualEchelon.extract m (F.map (homogeneousComponent 2))
    let J := homogeneousHeads m (Ideal.span (Set.range L.get))
    SquareStaircase J → ∃ a, Replayed m (Ideal.ofList F) (ResidualEchelon.extract m F) a h ∧ Matches a h ∧
      (∀ f ∈ a.rows, f ∈ Ideal.ofList F) ∧
      (∀ f ∈ a.rows, ∀ t ∈ f.support, RowTerm J (m.degree f) t) ∧
      (∀ f ∈ h.rows, ∀ t ∈ f.support, RowTerm J (m.degree f) t) := by
  intro L J hJ
  obtain ⟨tops,init,input⟩ := quadratic_opening (m := m) graded F quad reg
  have start (p) (hp : p ∈ ResidualEchelon.extract m F) (t) (ht : t ∈ p.support) := quadratic_term hJ p graded grevlex
    ((mem_restrictTotalDegree ..).mp (((ResidualEchelon.extract_spec m F).2.2
    (restrictTotalDegree (Fin r) K 2)).mpr (fun f hf => (mem_restrictTotalDegree ..).mpr (quad f hf)) p hp)) ht
  change (ResidualEchelon.extract m F).map highest = L at tops
  change LearnedRun m L h at trace
  change Input m (Ideal.ofList F) L at input
  rw [← tops] at trace input
  obtain ⟨a,hist,M,inside,_,terms⟩ := replay_with_terms _ init input trace graded grevlex (by rw [tops]; exact start)
  rw [tops] at terms
  refine ⟨a,hist,M,inside,terms,?_⟩
  intro f hf t ht
  rw [← M.rows] at hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  rw [head_top graded]
  apply terms p hp
  have hit := mem_support_iff.mp ht
  change coeff t (homogeneousComponent p.totalDegree p) ≠ 0 at hit
  rw [coeff_homogeneousComponent] at hit
  split at hit
  · exact mem_support_iff.mpr hit
  · exact (hit rfl).elim

end F4Support.AffineReturns.SquareReplay
