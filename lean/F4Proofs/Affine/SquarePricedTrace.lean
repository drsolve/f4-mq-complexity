import F4Proofs.Affine.SquareRecordedPrice

namespace F4Support.AffineReturns.SquareReplay

open Finset Mono Pairs SquareMQ SparseRow MvPolynomial DegreeCompletion
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ} {m : MonomialOrder (Fin (n+1))} {J : Set (Mono (n+1))}

abbrev Charges (m : MonomialOrder (Fin (n+1))) (K : Type*) [Field K]
    (J : Set (Mono (n+1))) (replay : Bool) := (d : ℕ) → Option (StageCharge m K J replay d)

/-- Store the two measured batches at the degree actually selected by
the queue. The next affine state uses the very rows and pruned reducer
list recorded in this step. Each update requires a previously empty entry. -/
inductive PricedReplay (m : MonomialOrder (Fin (n+1))) (J : Set (Mono (n+1)))
    (I : Ideal (Poly K (n+1))) (A L : List (Poly K (n+1))) :
    RoundState (n+1) K → RoundState (n+1) K → Charges m K J false → Charges m K J true → Prop where
  | start : PricedReplay m J I A L (initialState m A) (initialState m L) (fun _ => none) (fun _ => none)
  | step {a h d ls rs} (prev : PricedReplay m J I A L a h ls rs) (S : Learned m h d)
      (B : SymbolicBatch m a.rows.get I (pairSeeds m (selectedRows m a d)) d)
      (minimum : ∀ p ∈ h.queue, d ≤ (mlcm p.1 p.2).deg) (active : (selectedEdges h d).Nonempty)
      (range : 3 ≤ d ∧ d ≤ (n+1)+2) (empty : ls d = none ∧ rs d = none)
      (learn : StageCharge m K J false d) (aff : StageCharge m K J true d)
      (lsrc : learn.round.state = h) (lblock : learn.round.used = S.symbolic.reducers)
      (count : learn.round.targets.length = (selectedEdges h d).card)
      (asrc : aff.round.state = a)
      (rows : aff.round.targets.map aff.round.raw = S.targets.map (fun t => t.row m a.rows))
      (block : let raw := S.targets.map fun t => t.row m a.rows
        aff.round.used = prune B.reducers (univ.biUnion fun i : Fin raw.length => (raw.get i).support))
      (retained : aff.round.targets.length = (generators J d).card) :
      PricedReplay m J I A L
        (advance m a d (ResidualEchelon.extract m ((aff.round.targets.map aff.round.raw).map (sweep aff.round.used))))
        S.matrix.next (Function.update ls d (some learn)) (Function.update rs d (some aff))

private theorem PricedReplay.unspent {I : Ideal (Poly K (n+1))} {A L a h ls rs}
    (history : PricedReplay m J I A L a h ls rs) :
    ∀ p ∈ h.queue, ∀ b, (mlcm p.1 p.2).deg ≤ b → ls b = none ∧ rs b = none := by
  induction history with
  | start => exact fun _ _ _ _ => ⟨rfl,rfl⟩
  | @step a h d ls rs _ S _ minimum active _ _ learn aff _ _ _ _ _ _ _ ih =>
    intro p hp b le
    have gt := S.matrix.queue_above minimum p hp
    have diff : b ≠ d := by omega
    rw [Function.update_of_ne diff,Function.update_of_ne diff]
    obtain ⟨q,hq⟩ := active
    obtain ⟨old,deg⟩ := mem_filter.mp hq
    exact ih q old b (by rw [deg]; omega)

private theorem lift_priced {I : Ideal (Poly K (n+1))} {A L : List (Poly K (n+1))}
    (top : A.map highest = L) (init : ∀ f ∈ A, f ∈ I) (input : Input m I L)
    (ideal : J = homogeneousHeads m (Ideal.span (Set.range L.get)))
    (start : ∀ f ∈ A, ∀ t ∈ f.support, RowTerm J (m.degree f) t)
    (graded : ∀ u v : Exp (n+1), u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp (n+1), u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    (hJ : SquareStaircase J) {κ} (est : RowEstimates J κ)
    (opening : ∀ {s d}, LearnedRun m L s → (selectedEdges s d).Nonempty →
      (∀ p ∈ s.queue, d ≤ (mlcm p.1 p.2).deg) →
      3 ≤ d ∧ BatchOpening J (headsOf m s.rows) (selectedEdges s d) d)
    {h} (trace : LearnedRun m L h) :
    ∃ a ls rs, PricedReplay m J I A L a h ls rs ∧ Replayed m I A a h ∧ Matches a h ∧
      (∀ f ∈ a.rows, f ∈ I) ∧ ∀ f ∈ a.rows, ∀ t ∈ f.support, RowTerm J (m.degree f) t := by
  induction trace with
  | start => exact ⟨_,_,_,.start,top ▸ Replayed.start,top ▸ matches_initial graded A,init,start⟩
  | @step h d prev S minimum active ih =>
    obtain ⟨a,ls,rs,history,replayed,M,inside,terms⟩ := ih
    let run := learned_matrix_run prev
    obtain ⟨hd,O⟩ := opening prev active minimum
    obtain ⟨out,next,mem,B,eq⟩ := S.replay graded M input run minimum inside
    obtain ⟨learn,aff,lsrc,lblock,count,asrc,rows,block,retained⟩ :=
      matched_charges S B M input run O ideal terms graded active hd minimum hJ est
    have nextTerms := S.emitted_terms graded grevlex M input run minimum B out next eq
    have empty : ls d = none ∧ rs d = none := by
      obtain ⟨q,hq⟩ := active
      exact history.unspent q (mem_filter.mp hq).1 d (mem_filter.mp hq).2.le
    have result : out = ResidualEchelon.extract m ((aff.round.targets.map aff.round.raw).map (sweep aff.round.used)) := by
      rw [rows,block]; exact eq
    refine ⟨advance m a d out,Function.update ls d (some learn),Function.update rs d (some aff),?_,?_,next,fun f hf =>
      (List.mem_append.mp hf).elim (inside f) (mem f),fun f hf t ht => ?_⟩
    · rw [result]
      exact history.step S B minimum active ⟨hd,O.degree_le hJ active⟩ empty learn aff lsrc lblock count asrc rows block retained
    · rw [eq]; exact replayed.step S B
    · rcases List.mem_append.mp hf with old | fresh
      · exact terms f old t ht
      · exact ideal ▸ nextTerms f fresh t ht

/-- A single coherent replay and both of its cost records through any
finite homogeneous run starting at the echelon of the input quadrics. -/
theorem quadratic_priced_trace (F : List (Poly K (n+1))) (quad : ∀ f ∈ F, f.totalDegree ≤ 2)
    (reg : RingTheory.Sequence.IsWeaklyRegular (Poly K (n+1)) (F.map (homogeneousComponent 2)))
    (graded : ∀ u v : Exp (n+1), u.degree < v.degree → m.toSyn u < m.toSyn v)
    (grevlex : ∀ u v : Exp (n+1), u.degree = v.degree → m.toSyn u < m.toSyn v → dlt u v)
    {h} (trace : LearnedRun m (ResidualEchelon.extract m (F.map (homogeneousComponent 2))) h) :
    let L := ResidualEchelon.extract m (F.map (homogeneousComponent 2))
    let J := homogeneousHeads m (Ideal.span (Set.range L.get))
    ∀ {κ}, SquareStaircase J → RowEstimates J κ →
      ∃ a ls rs, PricedReplay m J (Ideal.ofList F) (ResidualEchelon.extract m F) L a h ls rs ∧
        Replayed m (Ideal.ofList F) (ResidualEchelon.extract m F) a h ∧ Matches a h := by
  intro L J κ hJ est
  obtain ⟨top,init,input⟩ := quadratic_opening (m := m) graded F quad reg
  have start (f) (hf : f ∈ ResidualEchelon.extract m F) (t) (ht : t ∈ f.support) := quadratic_term hJ f graded grevlex
    ((mem_restrictTotalDegree ..).mp (((ResidualEchelon.extract_spec m F).2.2 (restrictTotalDegree (Fin (n+1)) K 2)).mpr
      (fun p hp => (mem_restrictTotalDegree ..).mpr (quad p hp)) f hf)) ht
  obtain ⟨a,ls,rs,hist,replay,M,_⟩ := lift_priced top init input rfl start graded grevlex hJ est
    (fun tr act min => quadratic_batch_opening F quad reg graded grevlex tr act min hJ) trace
  exact ⟨a,ls,rs,hist,replay,M⟩

end F4Support.AffineReturns.SquareReplay
