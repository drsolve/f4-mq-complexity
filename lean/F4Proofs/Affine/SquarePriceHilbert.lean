import F4Proofs.Affine.SquarePrice45

namespace F4Support.AffineReturns.SquareReplay
namespace PriceEval

open Mono SquareMQ Finset
open scoped Classical

variable {r : ℕ} {J : Set (Mono r)}

/-- Splitting off the last variable counts all degree-e minimal generators,
including ones whose largest variable lies in a proper prefix. -/
theorem generators_card (hJ : SquareStaircase J) (e : ℕ) :
    (generators J e).card = ∑ i : Fin r,
      ((prefixSlice J (i.val+1) (e-1)).card - (prefixSlice J (i.val+1) e).card) := by
  classical
  let G := fun j => (generators J e).filter (inLevel j)
  have zero : G 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hm,lev⟩ := mem_filter.mp hv
    have eq : v = 0 := funext fun i => lev i (Nat.zero_le _)
    have := ideal_degree_two hJ (mem_filter.mp hm).2.1
    simp [eq,Mono.deg] at this
  have step (i : Fin r) : (G (i.val+1)).card = (G i.val).card +
      ((prefixSlice J (i.val+1) (e-1)).card - (prefixSlice J (i.val+1) e).card) := by
    have sub : G i.val ⊆ G (i.val+1) := fun v hv => mem_filter.mpr
      ⟨(mem_filter.mp hv).1,inLevel_mono (Nat.le_succ _) (mem_filter.mp hv).2⟩
    have split := card_sdiff_add_card_eq_card sub
    cases e with
    | zero =>
      have empty : generators J 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have := ideal_degree_two hJ (mem_filter.mp hv).2.1
        have := mem_degSlice.mp (mem_filter.mp hv).1
        omega
      simp [G,empty]
    | succ d =>
      let A := prefixSlice J i.val (d+1)
      let B := prefixSlice J (i.val+1) (d+1)
      let C := prefixSlice J (i.val+1) d
      let X := C.image (SquareMQ.timesVar i)
      have ab : A ⊆ B := fun v hv => by
        obtain ⟨deg,std,lev⟩ := mem_prefixSlice.mp hv
        exact mem_prefixSlice.mpr ⟨deg,std,inLevel_mono (Nat.le_succ _) lev⟩
      have level {v : Mono r} (lev : inLevel (i.val+1) v) : inLevel i.val v ↔ v i = 0 := by
        refine ⟨fun h => h i le_rfl,fun hi j hj => ?_⟩
        by_cases eq : j = i
        · simpa [eq] using hi
        · exact lev j (by have : j.val ≠ i.val := fun h => eq (Fin.ext h); omega)
      have inter : X ∩ B = B \ A := by
        ext v
        constructor
        · intro hv
          obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_inter.mp hv).1
          refine mem_sdiff.mpr ⟨(mem_inter.mp hv).2,fun ha => ?_⟩
          have := (mem_prefixSlice.mp ha).2.2 i le_rfl
          simp [SquareMQ.timesVar] at this
        · intro hv
          obtain ⟨hb,ha⟩ := mem_sdiff.mp hv
          have ⟨deg,std,lev⟩ := mem_prefixSlice.mp hb
          have pos : 0 < v i := Nat.pos_of_ne_zero (fun hz => ha (mem_prefixSlice.mpr ⟨deg,std,(level lev).2 hz⟩))
          exact mem_inter.mpr ⟨mem_image.mpr (divide_last hJ hb pos),hb⟩
      have diff : G (i.val+1) \ G i.val = X \ B := by
        ext v
        constructor
        · intro hv
          obtain ⟨old,missing⟩ := mem_sdiff.mp hv
          obtain ⟨gen,lev⟩ := mem_filter.mp old
          obtain ⟨slice,minimal⟩ := mem_filter.mp gen
          have pos := Nat.pos_of_ne_zero (fun hz => missing (mem_filter.mpr ⟨gen,(level lev).2 hz⟩))
          obtain ⟨w,rfl,std,wl⟩ := factor_minimal_last minimal lev pos
          have deg := mem_degSlice.mp slice
          rw [deg_timesVar] at deg
          exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,mem_prefixSlice.mpr ⟨by omega,std,wl⟩,rfl⟩,
            fun h => (mem_prefixSlice.mp h).2.1 minimal.1⟩
        · intro hv
          obtain ⟨hit,missing⟩ := mem_sdiff.mp hv
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hit
          obtain ⟨wd,std,wl⟩ := mem_prefixSlice.mp hw
          have deg := (deg_timesVar i w).trans (congrArg (·+1) wd)
          have lev := level_timesVar wl
          have hin := of_not_not (fun no => missing (mem_prefixSlice.mpr ⟨deg,no,lev⟩))
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_degSlice.mpr deg,minimal_of_times_last_mem hJ wl std hin⟩,lev⟩,fun low => ?_⟩
          have := (mem_filter.mp low).2 i le_rfl
          simp [SquareMQ.timesVar] at this
      have xc : X.card = C.card := card_image_of_injective _ (timesVar_injective i)
      have ai : A.card = B.card-C.card := hilbert_prefix_difference hJ i d
      have part := card_sdiff_add_card_inter X B
      rw [inter,card_sdiff_of_subset ab] at part
      rw [diff] at split
      change (G (i.val+1)).card = (G i.val).card + (C.card-B.card)
      omega
  have prefixCount (j : ℕ) (hj : j ≤ r) : (G j).card =
      ∑ i ∈ univ.filter (fun i : Fin r => i.val < j),
        ((prefixSlice J (i.val+1) (e-1)).card - (prefixSlice J (i.val+1) e).card) := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      let i : Fin r := ⟨j,by omega⟩
      have setEq : univ.filter (fun x : Fin r => x.val < j+1) =
          insert i (univ.filter (fun x : Fin r => x.val < j)) := by
        ext x
        simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,i]
        omega
      rw [setEq,sum_insert (by simp [i]),step i,ih (by omega),Nat.add_comm]
  simpa [G,inLevel_top] using prefixCount r le_rfl

/-- Hilbert coefficients at a prefix, with zero extension to all degrees. -/
def height (r j e : ℕ) : ℕ :=
  if j = r then r.choose e else (hilbertRow r (r-j))[e]?.getD 0

def lastDegree (r j : ℕ) := (hilbertRow r (r-j)).length-1

theorem height_eq (hJ : SquareStaircase J) {j : ℕ} (hj : j ≤ r) (e : ℕ) :
    height r j e = (prefixSlice J j e).card := by
  unfold height
  split_ifs with eq
  · subst j
    simpa [iteratedHilbert] using (prefixHilbert_computed hJ 0 r (by omega) e).symm
  · let i : Fin r := ⟨j,by omega⟩
    rw [hilbertRow_correct hJ i (r-j) (by dsimp [i]; omega)]
    by_cases h : e < cutoff J j+1
    · simp [i,List.getElem?_map,List.getElem?_range' h]
    · have empty : prefixSlice J j e = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hn => h (Nat.lt_succ_of_le ((prefix_nonempty_iff_le_cutoff hJ i e).mp hn)))
      rw [List.getElem?_eq_none (by simp [i]; omega),empty]; rfl

theorem lastDegree_eq (hJ : SquareStaircase J) (i : Fin r) : lastDegree r i.val = cutoff J i.val := by
  simp [lastDegree,hilbertRow_correct hJ i (r-i.val) (by omega)]

def mirror (r j e : ℕ) := (List.range (e+1)).findIdx (fun t => height r j e ≤ height r j t)

theorem mirror_eq (hJ : SquareStaircase J) (i : Fin r) (e : ℕ) :
    mirror r (i.val+1) e = mirrorIndex J i e := by
  let p := mirrorIndex J i e
  have hp : p ≤ e := Nat.find_min' _ le_rfl
  apply (List.findIdx_eq (by simp; omega : p < (List.range (e+1)).length)).2
  simp only [List.getElem_range,decide_eq_true_eq,height_eq hJ (Nat.succ_le_of_lt i.isLt)]
  exact ⟨height_at_mirror J i e,fun j hj => decide_eq_false (fun h => hj.not_ge (Nat.find_min' _ h))⟩

end PriceEval
end F4Support.AffineReturns.SquareReplay
