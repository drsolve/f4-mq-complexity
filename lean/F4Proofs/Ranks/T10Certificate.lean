import F4Proofs.Ranks.OneStepBound
import F4Proofs.Closure.WitnessObstruction

namespace F4Support.SquareMQ

/-- The integer comparison used by the finite T10 scan. r=q-1, the row
    is h₋, and the two counts are the keeps of the head and witness.
    A missing entry or a zero denominator cannot certify a comparison. -/
def checkT10Row (row : List ℕ) (D4 r Y Z : ℕ) : Bool := Id.run do
  if r = 0 || D4 = 0 then return false
  let t := min (r-1) (D4-1)
  let some u := row[r]? | return false
  let some v := row[r-1]? | return false
  let some a := row[t+1]? | return false
  let some b := row[t]? | return false
  return decide (0 < Z ∧ 0 < v ∧ 0 < a ∧ 0 < b ∧ b ≤ a ∧
    Z*(u*a*b^2+v*(a+b)*(a-b)^2) ≤ Y*v*a*b^2)

private theorem ceiling_le_of_integer_test {Y Z u v a b : ℕ}
    (ok : 0 < Z ∧ 0 < v ∧ 0 < a ∧ 0 < b ∧ b ≤ a ∧
      Z*(u*a*b^2+v*(a+b)*(a-b)^2) ≤ Y*v*a*b^2) :
    let R := (a:ℝ)/b
    (u:ℝ)/v + (1+1/R)*(R-1)^2 ≤ (Y:ℝ)/Z := by
  obtain ⟨zpos,vpos,apos,bpos,ba,bound⟩ := ok
  dsimp only
  have sz : (0:ℝ) < Z := by exact_mod_cast zpos
  have sv : (0:ℝ) < v := by exact_mod_cast vpos
  have sa : (0:ℝ) < a := by exact_mod_cast apos
  have sb : (0:ℝ) < b := by exact_mod_cast bpos
  have cmp : (Z:ℝ)*(u*a*b^2+v*(a+b)*(a-b)^2) ≤ (Y:ℝ)*v*a*b^2 := by
    have cast := (Nat.cast_le (α := ℝ)).2 bound
    push_cast [Nat.cast_sub ba] at cast
    exact cast
  calc
    _ = ((u:ℝ)*a*b^2+v*(a+b)*((a:ℝ)-b)^2)/(v*a*b^2) := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (by positivity) sz).2 (by linarith only [cmp])

/-- Soundness for every actual square staircase. A single successful
    exact comparison bounds F_r(b) simultaneously for all admissible b. -/
theorem checkT10Row_sound {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i : Fin m} (hi : i.val+1 < m) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {r Y Z : ℕ} (hr : 1 ≤ r) (cap : r ≤ cutoff J (i.val-1))
    (check : checkT10Row (hilbertRow m (m-i.val)) (cutoff J (i.val-3)) r Y Z = true) :
    ∀ b ≤ min r (cutoff J (i.val-2)), clippedRankRatio J (i.val-3) r b < (Y:ℝ)/Z := by
  obtain ⟨deep,peak⟩ := t10_prefix_indices hJ hi span
  let t := min (r-1) (cutoff J (i.val-3)-1)
  let H (n : ℕ) := (prefixSlice J i.val n).card
  have capRow : r ≤ cutoff J i.val := by
    apply (prefix_nonempty_iff_le_cutoff hJ i _).1
    exact prefix_nonempty_up_level (Nat.sub_le _ 1)
      ((prefix_nonempty_iff_le_cutoff hJ ⟨i.val-1,by omega⟩ _).2 cap)
  have entry (n : ℕ) (hn : n ≤ cutoff J i.val) :
      (hilbertRow m (m-i.val))[n]? = some (H n) := by
    rw [hilbertRow_correct hJ i _ (by omega)]
    simp [H, List.getElem?_map, List.getElem?_range' (show n < cutoff J i.val+1 by omega)]
  have ea := entry (t+1) (by dsimp [t]; omega)
  have eb := entry t (by dsimp [t]; omega)
  dsimp only [t] at ea eb
  have bound : 0 < Z ∧ 0 < H (r-1) ∧ 0 < H (t+1) ∧ 0 < H t ∧ H t ≤ H (t+1) ∧
      Z*(H r*H (t+1)*H t^2+H (r-1)*(H (t+1)+H t)*(H (t+1)-H t)^2) ≤
        Y*H (r-1)*H (t+1)*H t^2 := by
    simpa [checkT10Row, t, Nat.ne_of_gt hr, Nat.ne_of_gt peak, ea, eb,
      entry r capRow, entry (r-1) (by omega)] using check
  have cmp := ceiling_le_of_integer_test bound
  have idx : r-1+1=r := by omega
  intro b hb
  apply (t10_of_span hJ hi span hr cap hb).trans_le
  simpa only [prefixRatio, prefixHeight, idx, H, t] using cmp

/-- T10 expressed entirely in scanned integers, including the cutoff and
    the keeps. eY and eZ are actual degrees in the order-k row. -/
def checkT10At (m k eY eZ r : ℕ) : Bool :=
  checkT10Row (hilbertRow m (k+1)) ((hilbertRow m (k+4)).length-1) r
    (hilbertBoundary m k eY).2 (hilbertBoundary m k eZ).2

theorem checkT10At_sound {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {i : Fin m} (hi : i.val+1 < m) (span : cutoff J i.val+2 ≤ cutoff J (i.val+1))
    {eY eZ r : ℕ} (Ycap : eY ≤ cutoff J (i.val+1)) (Zcap : eZ ≤ cutoff J (i.val+1))
    (hr : 1 ≤ r) (cap : r ≤ cutoff J (i.val-1))
    (check : checkT10At m (m-(i.val+1)) eY eZ r = true) :
    ∀ b ≤ min r (cutoff J (i.val-2)), clippedRankRatio J (i.val-3) r b <
      (keepAt J i eY : ℝ)/keepAt J i eZ := by
  obtain ⟨deep,_⟩ := t10_prefix_indices hJ hi span
  let k := m-(i.val+1)
  have len := congrArg List.length (hilbertRow_correct hJ (⟨i.val-3,by omega⟩ : Fin m)
    (k+4) (by change i.val-3+(k+4)=m; dsimp [k]; omega))
  change (hilbertRow m (k+4)).length = _ at len
  simp only [List.length_map, List.length_range'] at len
  apply checkT10Row_sound hJ hi span hr cap
  unfold checkT10At at check
  change checkT10Row (hilbertRow m (k+1)) ((hilbertRow m (k+4)).length-1) r _ _ = true at check
  rw [len, hilbertBoundary_correct hJ i hi eY Ycap, hilbertBoundary_correct hJ i hi eZ Zcap] at check
  simpa only [show k+1=m-i.val by dsimp [k]; omega, Nat.add_one_sub_one] using check

end F4Support.SquareMQ
