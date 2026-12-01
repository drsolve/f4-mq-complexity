import F4Proofs.Affine.SquarePrefixEvaluation

namespace F4Support.AffineReturns.SquareReplay.PriceEval

open Finset Mono SquareMQ SparseRow

variable {n : ℕ} {J : Set (Mono (n+1))}

private theorem drop_eq (hJ : SquareStaircase J) (d) (i : Fin (n+1)) (e) :
    dropAt (profile (n+1) d) i.val e =
      (prefixSlice J (i.val+1) (e-1)).card - (prefixSlice J (i.val+1) e).card := by
  simp only [dropAt,profile_H,height_eq hJ (Nat.succ_le_of_lt i.isLt)]

private theorem gen_eq (hJ : SquareStaircase J) (d e) :
    gen (profile (n+1) d) (n+1) e = (generators J e).card := by
  simp only [gen,generators_card hJ,drop_eq hJ]

private theorem charge_eq (hJ : SquareStaircase J) (aff : Bool) (d) (i : Fin (n+1)) (e a) :
    let h := profile (n+1) d
    charge h (baseAt (n+1) aff h) i e a = classCharge J (stageLayers aff) i e a := by
  dsimp only
  simp only [charge,baseAt,standard,classCharge,drop_eq hJ]
  simp only [profile_D,profile_H,
    lastDegree_eq hJ i,height_eq hJ (Nat.succ_le_of_lt i.isLt)]
  rfl

/-- The executable degree budget computes the abstract matrix price for every
square staircase, including empty batches and the truncated last layer. -/
theorem budget_price (hJ : SquareStaircase J) (aff : Bool) (d : ℕ) (ω : ℝ) :
    (budget n aff d).price ω = squareDegreePrice J aff d ω := by
  let h := profile (n+1) d
  have next : (fun (i : Fin (n+1)) t => if hi : i.val < n+1 then
      entries h d (⟨i.val,hi⟩ : Fin (n+1)) t else 0) = squareEntry J d := by
    funext i t
    simp only [dif_pos i.isLt,h,entries_eq hJ]
  have entry (i : Fin (n+1)) (t) : entries h d i t = squareEntry J d i t := entries_eq hJ d i t
  have cap : caps h d = squareCap J d := funext (caps_eq hJ d)
  have mass (c : Fin (n+1) → ℕ) : (∑ t ∈ stageLayers aff d, (table d (squareEntry J d)
      c (enteringCharge J (stageLayers aff) d (squareEntry J d)) (fun _ => 0) (n+1)).get t) =
      openingMass J d (stageLayers aff) (stageLayers aff d) c := by simp only [openingMass,table_mass]
  have restricted (i l : Fin (n+1)) :
      (fun j : Fin (n+1) => if j.val+1 ≤ l.val then
        min (squareCap J d j) (h.D (j.val+1) + if i.val < j.val+1 then 1 else 0) else squareCap J d j) =
      (fun j : Fin (n+1) => if j.val+1 ≤ l.val then
        min (squareCap J d j) (cutoff J (j.val+1) + if i.val < j.val+1 then 1 else 0) else squareCap J d j) := by
    funext j
    by_cases hj : j.val+1 ≤ l.val
    · have eq := lastDegree_eq hJ (⟨j.val+1,hj.trans_lt l.isLt⟩ : Fin (n+1))
      simp only [if_pos hj,h,profile_D,eq]
    · simp only [if_neg hj]
  have born : (fun (i : Fin (n+1)) t => if hi : i.val < n+1 then
      ∑ e ∈ range (min d (t+1)), charge h (baseAt (n+1) aff h) (⟨i.val,hi⟩ : Fin (n+1)) e
        (if hi : i.val < n+1 then entries h d (⟨i.val,hi⟩ : Fin (n+1)) t else 0) else 0) =
      enteringCharge J (stageLayers aff) d (squareEntry J d) := by
    funext i t
    simp only [dif_pos i.isLt,entry,h,charge_eq hJ,enteringCharge]
  have copies : (fun l : Fin (n+1) => dropAt h l.val (d-1)) = classCount J d := by
    funext l
    exact drop_eq hJ d l (d-1)
  dsimp only [h] at copies restricted
  have copyAt := fun l => congrFun copies l
  unfold budget Budget.price
  simp only [withValue,lookup_grid]
  rw [next,born,cap]
  simp only [mass,restricted,copyAt,gen_eq hJ,table_width,greatest_eq]
  simp only [squareDegreePrice,freeLabels_card hJ,prefixWidth,stageRowCap,candidateSlots_card,
    standard]
  rfl

end F4Support.AffineReturns.SquareReplay.PriceEval
