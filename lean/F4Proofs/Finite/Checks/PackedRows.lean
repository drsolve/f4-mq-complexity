import F4Proofs.Finite.Checks.FiniteRows
import Mathlib.Data.Nat.Choose.Bounds

namespace F4Support.SquareMQ.Packed

/-- Base-`2^w` digits in decreasing significance. The highest degree is
the least significant digit, where the rank scan does most of its lookups. -/
structure Row where
  data : ℕ
  top : ℕ

def entry (w : ℕ) (r : Row) (i : ℕ) : ℕ :=
  let n := r.top-i
  (r.data &&& ((1 <<< ((n+1)*w))-1)) >>> (n*w)

/-- Truncate the binomial row at half the dimension before taking differences. -/
def initial (m : ℕ) : Row :=
  ⟨((1 <<< (m+1))+1)^m >>> ((m-m/2)*(m+1)), m/2⟩

private def lastRise (w : ℕ) (r : Row) : ℕ → ℕ
  | 0 => 0
  | i+1 => if entry w r i < entry w r (i+1) then i+1 else lastRise w r i

def next (w : ℕ) (r : Row) : Row :=
  let d := lastRise w r r.top
  let x := r.data >>> ((r.top-d)*w)
  ⟨x - (x >>> w), d⟩

private def pack (B : ℕ) (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => B * pack B h n + h n

private theorem pack_sum (B : ℕ) (h : ℕ → ℕ) (n : ℕ) :
    pack B h n = ∑ i ∈ Finset.range n, h i * B^(n-1-i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Finset.mul_sum,Finset.sum_range_succ]
    simp only [Nat.add_one_sub_one,Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have lt := Finset.mem_range.mp hi
    rw [show n-i = (n-1-i)+1 by omega,pow_succ]
    ring

private theorem drop_suffix {B : ℕ} {h : ℕ → ℕ} (bound : ∀ i, h i < B)
    {n s : ℕ} (hs : s ≤ n) : pack B h n / B^(n-s) = pack B h s := by
  induction n with
  | zero => have eq : s=0 := by omega
            simp [eq,pack]
  | succ n ih =>
    by_cases eq : s=n+1
    · simp [eq]
    · rw [show n+1-s=(n-s)+1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
        pack, Nat.mul_add_div (by have := bound n; omega),Nat.div_eq_of_lt (bound n),Nat.add_zero]
      exact ih (by omega)

private noncomputable abbrev height {m : ℕ} (J : Set (Mono m)) (j d : ℕ) := (prefixSlice J j d).card

structure Represents {m : ℕ} (J : Set (Mono m)) (j : ℕ) (r : Row) : Prop where
  digits : r.data = pack (2^(m+1)) (height J j) (r.top+1)

private theorem height_bound {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) (j t : ℕ) :
    height J j t < 2^(m+1) := by
  classical
  have incl : prefixSlice J j t ⊆ standardSlice J t := Finset.filter_subset _ _
  have c := Finset.card_le_card incl
  rw [hJ.2.2] at c
  exact (c.trans (Nat.choose_le_two_pow m t)).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos m; omega)

private theorem shift_div (x w n : ℕ) : x >>> (n*w) = x / (2^w)^n := by
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm n w,pow_mul]

theorem Represents.get {m j : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    {r : Row} (R : Represents J j r) {d : ℕ} (hd : d ≤ r.top) :
    entry (m+1) r d = height J j d := by
  simp only [entry,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,shift_div]
  rw [Nat.mul_comm (r.top-d+1) (m+1), pow_mul, pow_succ,
    Nat.mod_mul_right_div_self,R.digits,
    show r.top-d=r.top+1-(d+1) by omega, drop_suffix (height_bound hJ j) (by omega),
    pack,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (height_bound hJ j d)]

theorem initial_represents {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J) :
    Represents J m (initial m) := by
  let B := 2^(m+1)
  have bin : (B+1)^m = pack B (height J m) (m+1) := by
    rw [add_comm B,add_pow,pack_sum]
    simp [height,prefix_top,hJ.2.2,mul_comm]
  constructor
  simp only [initial,Nat.shiftLeft_eq,one_mul,shift_div]
  change (B+1)^m / B^(m-m/2) = _
  rw [bin,show m-m/2=m+1-(m/2+1) by omega]
  exact drop_suffix (height_bound hJ m) (by omega)

private theorem lastRise_eq {w D : ℕ} {r : Row} (n : ℕ) (cap : D ≤ n)
    (rise : ∀ i < n, entry w r i < entry w r (i+1) ↔ i < D) :
    lastRise w r n = D := by
  induction n with
  | zero => simp [lastRise]; omega
  | succ n ih =>
    rw [lastRise]
    split <;> rename_i cmp
    · have := (rise n (by omega)).mp cmp; omega
    · exact ih (by have := mt (rise n (by omega)).mpr cmp; omega) (fun i hi => rise i (by omega))

/-- Truncating to the last rise makes every digit subtraction borrow-free. -/
theorem next_represents {m : ℕ} {J : Set (Mono m)} (hJ : SquareStaircase J)
    (j : Fin m) {r : Row} (R : Represents J (j.val+1) r) (cap : cutoff J j.val ≤ r.top) :
    (next (m+1) r).top = cutoff J j.val ∧ Represents J j.val (next (m+1) r) := by
  let D := cutoff J j.val
  let H := height J (j.val+1)
  let h := height J j.val
  let B := 2^(m+1)
  have rise (i : ℕ) : H i < H (i+1) ↔ i < D := by
    have dif := hilbert_prefix_difference hJ j i
    have alive := prefix_nonempty_iff_le_cutoff hJ j (i+1)
    rw [← Finset.card_pos] at alive
    dsimp [H,h,D,height] at *
    omega
  have top : lastRise (m+1) r r.top = D := lastRise_eq _ cap (fun i hi => by
    rw [R.get hJ (by omega : i ≤ r.top), R.get hJ (by omega : i+1 ≤ r.top)]; exact rise i)
  have diff (i : ℕ) (hi : i ≤ D) : pack B h (i+1) + pack B H i = pack B H (i+1) := by
    induction i with
    | zero =>
      have zero (l : ℕ) (hl : l ≤ m) : height J l 0 = 1 := by
        rw [height,prefixHilbert_computed hJ (m-l) l (by omega)]
        cases m-l <;> simp [iteratedHilbert]
      simp [pack,H,h,zero _ (by omega : j.val ≤ m),zero _ (by omega : j.val+1 ≤ m)]
    | succ i ih =>
      have step : h (i+1) + H i = H (i+1) := by
        rw [show h (i+1) = H (i+1) - H i from hilbert_prefix_difference hJ j i]
        exact Nat.sub_add_cancel ((rise i).2 (by omega)).le
      calc
        _ = B * (pack B h (i+1) + pack B H i) + (h (i+1) + H i) := by
          change B * pack B h (i+1) + h (i+1) + (B * pack B H i + H i) = _
          ring
        _ = _ := by rw [ih (by omega),step]; rfl
  have head : r.data >>> ((r.top-D)*(m+1)) = pack B H (D+1) := by
    rw [shift_div,R.digits,show r.top-D=r.top+1-(D+1) by omega]
    exact drop_suffix (height_bound hJ _) (by omega)
  refine ⟨top,⟨?_⟩⟩
  simp only [next,top,head,Nat.shiftRight_eq_div_pow]
  change pack B H (D+1) - pack B H (D+1) / B = pack B h (D+1)
  have tail : pack B H (D+1) / B = pack B H D := by
    simpa using drop_suffix (height_bound hJ (j.val+1)) (Nat.le_succ D)
  rw [tail,← diff D le_rfl,Nat.add_sub_cancel]

end F4Support.SquareMQ.Packed
