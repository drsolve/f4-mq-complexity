import F4Proofs.Affine.AffineReturnPairs
import F4Proofs.Foundations.Counts

namespace F4Support.AffineReturns

open Mono Pairs Finset

variable {r : ℕ}

/-- The last variable is z. Within the degree-a homogeneous slice, this is
the column labelled by the affine monomial v. -/
def liftColumn (a : ℕ) (v : Mono r) : Mono (r+1) :=
  Fin.lastCases (a-v.deg) v

@[simp] theorem liftColumn_last (a : ℕ) (v : Mono r) :
    liftColumn a v (Fin.last r) = a-v.deg := by simp [liftColumn]
@[simp] theorem liftColumn_cast (a : ℕ) (v : Mono r) (i : Fin r) :
    liftColumn a v i.castSucc = v i := by simp [liftColumn]

theorem liftColumn_degree {a : ℕ} {v : Mono r} (hv : v.deg ≤ a) :
    (liftColumn a v).deg = a := by
  rw [Mono.deg, Fin.sum_univ_castSucc]
  simp only [liftColumn_cast, liftColumn_last]
  change v.deg + (a-v.deg) = a
  omega

theorem liftColumn_injective (a : ℕ) : Function.Injective (liftColumn (r := r) a) := by
  intro u v eq
  exact funext fun i => by simpa using congrFun eq i.castSucc

/-- Divisibility and hence the ordered list of eligible reducers agree
until a pivot divisible by z has been inserted. -/
theorem free_head_divides (a : ℕ) (u v : Mono r) :
    liftColumn u.deg u ≤ liftColumn a v ↔ u ≤ v := by
  constructor
  · intro h i
    simpa using h i.castSucc
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using h j

/-- A maintained head with no last-variable factor. -/
def freeHead (u : Mono r) := liftColumn u.deg u

private theorem freeHead_inj : Function.Injective (freeHead (r := r)) := by
  intro u v eq
  exact funext fun i => by simpa [freeHead] using congrFun eq i.castSucc

@[simp] theorem freeHead_le {u v : Mono r} : freeHead u ≤ freeHead v ↔ u ≤ v :=
  free_head_divides v.deg u v

@[simp] theorem freeHead_lt {u v : Mono r} : freeHead u < freeHead v ↔ u < v := by
  simp [lt_iff_le_not_ge]

@[simp] theorem freeHead_lcm (u v : Mono r) :
    mlcm (freeHead u) (freeHead v) = freeHead (mlcm u v) := by
  funext j
  cases j using Fin.lastCases with
  | last => simp [freeHead,mlcm_apply]
  | cast j => simp [freeHead,mlcm_apply]

@[simp] theorem freeHead_deg (u : Mono r) : (freeHead u).deg = u.deg := liftColumn_degree le_rfl

def liftPair (p : Mono r × Mono r) := (freeHead p.1,freeHead p.2)

@[simp] theorem free_retained {k : ℕ} (old : Fin k → Mono r) (v : Mono r) (a : Fin k) :
    retained (fun j => freeHead (old j)) (freeHead v) a ↔ retained old v a := by
  simp [retained,freeHead_inj.eq_iff]

@[simp] theorem free_survives (p : Mono r × Mono r) (v : Mono r) :
    survivesInsertion (liftPair p) (freeHead v) ↔ survivesInsertion p v := by
  simp [survivesInsertion,liftPair]

/-- Candidate creation, earliest equal-lcm representatives and deletion
of old pending pairs all commute with the free-head embedding. -/
theorem insertQueue_lift {k : ℕ} (old : Fin k → Mono r) (v : Mono r)
    (pending : Finset (Mono r × Mono r)) :
    insertQueue (fun j => freeHead (old j)) (freeHead v) (pending.image liftPair) =
      (insertQueue old v pending).image liftPair := by
  classical
  ext p
  simp only [insertQueue,newPairs,mem_union,mem_filter,mem_image,mem_univ,true_and,free_retained]
  constructor
  · rintro (⟨⟨q,hq,rfl⟩,surv⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨q,Or.inl ⟨hq,(free_survives q v).mp surv⟩,rfl⟩
    · exact ⟨(old j,v),Or.inr ⟨j,hj,rfl⟩,rfl⟩
  · rintro ⟨q,(⟨hq,surv⟩ | ⟨j,hj,rfl⟩),rfl⟩
    · exact Or.inl ⟨⟨q,hq,rfl⟩,(free_survives q v).mpr surv⟩
    · exact Or.inr ⟨j,hj,rfl⟩

/-- Every degree batch, hence also the minimum pending one, is identical
under the lift before the first degree fall. -/
theorem batch_lift (d : ℕ) (pending : Finset (Mono r × Mono r)) :
    (pending.image liftPair).filter (fun p => (mlcm p.1 p.2).deg = d) =
      (pending.filter (fun p => (mlcm p.1 p.2).deg = d)).image liftPair := by
  classical
  ext p
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,deg⟩
    exact ⟨q,⟨hq,by simpa [liftPair] using deg⟩,rfl⟩
  · rintro ⟨q,⟨hq,deg⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩,by simpa [liftPair] using deg⟩

/-- Within the lifted slice, grevlex reads affine total degree first and
then the original same-degree grevlex order. -/
theorem liftColumn_order {a : ℕ} {u v : Mono r} (hu : u.deg ≤ a) (hv : v.deg ≤ a) :
    dlt (liftColumn a u) (liftColumn a v) ↔
      u.deg < v.deg ∨ (u.deg = v.deg ∧ dlt u v) := by
  rw [dlt_iff_exists_exp ((liftColumn_degree hu).trans (liftColumn_degree hv).symm)]
  constructor
  · rintro ⟨i, hi, later⟩
    cases i using Fin.lastCases with
    | last =>
      simp only [liftColumn_last] at hi
      exact Or.inl (by omega)
    | cast j =>
      have same := later (Fin.last r) j.isLt
      simp only [liftColumn_last] at same
      have deg : u.deg = v.deg := by omega
      refine Or.inr ⟨deg,(dlt_iff_exists_exp deg).2 ⟨j,by simpa using hi,?_⟩⟩
      intro k hk
      simpa using later k.castSucc hk
  · rintro (lt | ⟨eq, small⟩)
    · refine ⟨Fin.last r,?_,fun j hj => False.elim (by have := j.isLt; simp at hj; omega)⟩
      simp only [liftColumn_last]
      omega
    · obtain ⟨i,hi,later⟩ := (dlt_iff_exists_exp eq).mp small
      refine ⟨i.castSucc,by simpa using hi,?_⟩
      intro j
      cases j using Fin.lastCases with
      | last => simp [eq]
      | cast j => intro hj; simpa using later j hj

/-- Dropping the z coordinate is inverse to lifting. Consequently the
affine and homogeneous matrices at this degree differ only by column labels. -/
def columnEquiv (r a : ℕ) : {v : Mono r // v.deg ≤ a} ≃ {w : Mono (r+1) // w.deg = a} where
  toFun v := ⟨liftColumn a v.val, liftColumn_degree v.property⟩
  invFun w := ⟨fun i => w.val i.castSucc, by
    have sum := w.property
    rw [Mono.deg,Fin.sum_univ_castSucc] at sum
    change (∑ i : Fin r, w.val i.castSucc) ≤ a
    omega⟩
  left_inv v := Subtype.ext (funext fun i => liftColumn_cast ..)
  right_inv w := by
    apply Subtype.ext
    funext j
    cases j using Fin.lastCases with
    | cast j => simp only [liftColumn_cast]
    | last =>
      have sum := w.property
      rw [Mono.deg,Fin.sum_univ_castSucc] at sum
      simp only [liftColumn_last,Mono.deg]
      omega

/-- An ordinary or reduced echelon row keeps the same pivot, including
lower-degree pivots, when transported across the fixed-degree column map. -/
theorem pivot_lift {K : Type*} [Zero K] (a : ℕ)
    (row : {v : Mono r // v.deg ≤ a} → K) (pivot : {v : Mono r // v.deg ≤ a}) :
    let E := columnEquiv r a
    (row pivot ≠ 0 ∧ ∀ v, (pivot.val.deg < v.val.deg ∨
      (pivot.val.deg = v.val.deg ∧ dlt pivot.val v.val)) → row v = 0) ↔
    (row (E.symm (E pivot)) ≠ 0 ∧ ∀ w, dlt (E pivot).val w.val → row (E.symm w) = 0) := by
  dsimp only
  simp only [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨nonzero,greatest⟩
    refine ⟨nonzero,fun w => ?_⟩
    obtain ⟨v,rfl⟩ := (columnEquiv r a).surjective w
    intro h
    rw [Equiv.symm_apply_apply]
    exact greatest v ((liftColumn_order pivot.property v.property).mp h)
  · rintro ⟨nonzero,greatest⟩
    refine ⟨nonzero,fun v h => ?_⟩
    simpa using greatest (columnEquiv r a v) ((liftColumn_order pivot.property v.property).mpr h)

/-- Each affine reducer term q t lifts to exactly the term introduced by
the homogeneous multiple of the same row (u is its head). -/
theorem liftColumn_reducer_term {a : ℕ} (q u t : Mono r)
    (rowDegree : t.deg ≤ u.deg) (fits : q.deg + u.deg ≤ a) :
    liftColumn a (q+t) =
      liftColumn (a-u.deg) q + liftColumn u.deg t := by
  have sumDeg : (q+t).deg = q.deg+t.deg := Finset.sum_add_distrib
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [Pi.add_apply,liftColumn_last,sumDeg]
    omega
  | cast j => simp only [Pi.add_apply,liftColumn_cast]

/-- Symbolic preprocessing with the earliest eligible reducer. The seeds
are all columns of the selected pair halves, including their lcms. -/
inductive PreColumn {k : ℕ} (head : Fin k → Mono r) (tail : Fin k → Set (Mono r))
    (seeds : Set (Mono r)) : Mono r → Prop where
  | seed {m} : m ∈ seeds → PreColumn head tail seeds m
  | reduce {m i t} : PreColumn head tail seeds m → head i ≤ m →
      (∀ j < i, ¬ head j ≤ m) → t ∈ tail i →
      PreColumn head tail seeds (mdiv m (head i) + t)

private theorem reduced_degree {m u t : Mono r} (divides : u ≤ m) (row : t.deg ≤ u.deg) :
    (mdiv m u + t).deg ≤ m.deg := by
  have diff := deg_mdiv divides
  have add : (mdiv m u + t).deg = (mdiv m u).deg + t.deg := Finset.sum_add_distrib
  omega

private theorem reduce_lift {a : ℕ} {m u t : Mono r} (fits : m.deg ≤ a)
    (divides : u ≤ m) (row : t.deg ≤ u.deg) :
    mdiv (liftColumn a m) (liftColumn u.deg u) + liftColumn u.deg t =
      liftColumn a (mdiv m u + t) := by
  have diff := deg_mdiv divides
  have add : (mdiv m u + t).deg = (mdiv m u).deg + t.deg := Finset.sum_add_distrib
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [Pi.add_apply,mdiv,liftColumn_last,Nat.sub_self,Nat.sub_zero,add]
    omega
  | cast j => simp only [Pi.add_apply,mdiv,liftColumn_cast]

/-- Before the first non-free head, the *whole* symbolic preprocessing
closure commutes with homogenization, including recursively appended rows. -/
theorem preprocessing_lift {a k : ℕ} (head : Fin k → Mono r) (tail : Fin k → Set (Mono r))
    (seeds : Set (Mono r)) (seedDegree : ∀ m ∈ seeds, m.deg ≤ a)
    (rowDegree : ∀ i t, t ∈ tail i → t.deg ≤ (head i).deg) (M : Mono (r+1)) :
    PreColumn (fun i => liftColumn (head i).deg (head i))
      (fun i => liftColumn (head i).deg '' tail i) (liftColumn a '' seeds) M ↔
    ∃ m, PreColumn head tail seeds m ∧ m.deg ≤ a ∧ liftColumn a m = M := by
  constructor
  · intro h
    induction h with
    | seed hm =>
      obtain ⟨m,hm,rfl⟩ := hm
      exact ⟨m,.seed hm,seedDegree m hm,rfl⟩
    | @reduce col i term _ div first ht ih =>
      obtain ⟨m,hm,fit,rfl⟩ := ih
      obtain ⟨t,ht,rfl⟩ := ht
      have dv := (free_head_divides a (head i) m).mp div
      have row := rowDegree i t ht
      exact ⟨_,.reduce hm dv (fun j hj le => first j hj ((free_head_divides ..).mpr le)) ht,
        (reduced_degree dv row).trans fit,(reduce_lift fit dv row).symm⟩
  · rintro ⟨m,h,fit,rfl⟩
    clear fit
    suffices result : m.deg ≤ a ∧
        PreColumn (fun i => liftColumn (head i).deg (head i))
          (fun i => liftColumn (head i).deg '' tail i) (liftColumn a '' seeds) (liftColumn a m) from
      result.2
    induction h with
    | seed hm => exact ⟨seedDegree _ hm,.seed ⟨_,hm,rfl⟩⟩
    | @reduce m i t _ div first ht ih =>
      have row := rowDegree i t ht
      refine ⟨(reduced_degree div row).trans ih.1,?_⟩
      rw [← reduce_lift ih.1 div row]
      exact .reduce ih.2 ((free_head_divides ..).mpr div)
        (fun j hj le => first j hj ((free_head_divides ..).mp le)) ⟨_,ht,rfl⟩

end F4Support.AffineReturns
