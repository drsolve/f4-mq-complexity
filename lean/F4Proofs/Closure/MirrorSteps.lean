import F4Proofs.Closure.ExceptionalSteps
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace F4Support.SquareMQ

/-- Degrees here are absolute: D is the integer peak, E the last positive
degree. In particular the offset-zero rounding error is κ D. -/
def mirrorSample (T : ℕ → ℕ) (κ : ℕ → ℝ) (u : ℕ) : ℝ := T u + 1 - κ u

/-- The sampled consequences of L1 used in the transition proof. Strict
slope greater than two applies from D only if D is on the descending branch. -/
structure MirrorSamples (D E : ℕ) (T : ℕ → ℕ) (κ : ℕ → ℝ) : Prop where
  pos : ∀ u, D ≤ u → u ≤ E → 0 < κ u
  rounded : ∀ u, D < u → u ≤ E → κ u ≤ 1
  chord : ∀ x y b, D ≤ x-b → b ≤ x → 0 < b → x < y → y ≤ E →
    mirrorSample T κ x - mirrorSample T κ (x-b) <
      mirrorSample T κ y - mirrorSample T κ (y-b)
  slope : ∀ z a, D ≤ z → z < a → a ≤ E → (D < z ∨ κ z ≤ 1) →
    2 * ((a : ℝ) - z) < mirrorSample T κ a - mirrorSample T κ z

/-- Extract the sampled input directly from the smooth conclusions of L1.
The exceptional rounding convention at D is kept separate from the floor
identity at all later degrees. -/
theorem MirrorSamples.of_convex {D E : ℕ} {T : ℕ → ℕ} {κ : ℕ → ℝ}
    {c : ℝ → ℝ} {domain : Set ℝ} {peak : ℝ}
    (convex : StrictConvexOn ℝ domain c) (peakMem : peak ∈ domain)
    (peakSlope : ∀ x ∈ domain, peak < x → 2 < (c x-c peak)/(x-peak))
    (near : peak < (D : ℝ)+1)
    (mem : ∀ u : ℕ, D ≤ u → u ≤ E → (u : ℝ) ∈ domain)
    (samples : ∀ u : ℕ, D ≤ u → u ≤ E → c u = mirrorSample T κ u)
    (floor_eq : ∀ u : ℕ, D < u → u ≤ E → ⌊c u⌋ = (T u : ℤ))
    (endpoint : 0 < κ D ∧ (κ D ≤ 1 → peak ≤ D)) : MirrorSamples D E T κ := by
  have bounds (u : ℕ) (hu : D < u) (he : u ≤ E) : 0 < κ u ∧ κ u ≤ 1 := by
    have lo := Int.floor_le (c u)
    have hi := Int.lt_floor_add_one (c u)
    rw [floor_eq u hu he] at lo hi
    rw [samples u hu.le he] at lo hi
    simp only [Int.cast_natCast, mirrorSample] at lo hi
    constructor <;> linarith
  refine ⟨fun u hu he => ?_, fun u hu he => (bounds u hu he).2, ?_, ?_⟩
  · rcases hu.eq_or_lt with rfl | lt
    · exact endpoint.1
    · exact (bounds u lt he).1
  · intro x y b low bx hb xy he
    have hx : ((x:ℝ)-b) ∈ domain := by
      rw [← Nat.cast_sub bx]; exact mem _ low (by omega)
    have h := chord_increment_lt convex (by exact_mod_cast xy : (x:ℝ) < y)
      (by exact_mod_cast hb : (0:ℝ) < b) hx (mem y (by omega) he)
    rw [← Nat.cast_sub bx, ← Nat.cast_sub (by omega : b ≤ y)] at h
    simpa only [samples x (by omega) (by omega), samples (x-b) low (by omega),
      samples y (by omega) he, samples (y-b) (by omega) (by omega)] using h
  · intro z a hz za ha side
    have pz : peak ≤ z := by
      rcases hz.eq_or_lt with rfl | lt
      · exact endpoint.2 (side.resolve_left (lt_irrefl _))
      · have h : (D:ℝ)+1 ≤ z := by exact_mod_cast lt
        linarith
    have zlt : (z:ℝ) < a := by exact_mod_cast za
    have ma := mem a (by omega) ha
    have slope : 2 < (c a-c z)/((a:ℝ)-z) := by
      rcases pz.eq_or_lt with eq | lt
      · simpa only [eq] using peakSlope a ma (pz.trans_lt zlt)
      · exact (peakSlope z (mem z hz (by omega)) lt).trans
          (convex.slope_strict_mono_adjacent peakMem ma lt zlt)
    rw [samples a (by omega) ha, samples z hz (by omega)] at slope
    exact (lt_div_iff₀ (sub_pos.mpr zlt)).mp slope

/-- Signed integer discrepancy between the two threshold increments. -/
def chordDefect (T : ℕ → ℕ) (y a b : ℕ) : ℤ :=
  ((T y : ℤ) - T (y-b)) - ((T a : ℤ) - T (a-b))

def mirrorTrigger (T : ℕ → ℕ) (κ : ℕ → ℝ) (y a b : ℕ) : Prop :=
  chordDefect T y a b = 1 ∨ (chordDefect T y a b = 0 ∧ κ (a-b) ≤ κ (y-b))

namespace MirrorSamples
variable {D E : ℕ} {T : ℕ → ℕ} {κ : ℕ → ℝ} (R : MirrorSamples D E T κ)
include R

theorem defect {y a b : ℕ} (hy : D < y) (hya : y < a) (ha : a ≤ E)
    (hb : 0 < b) (hby : b ≤ y-D) :
    chordDefect T y a b ≤ 1 ∧
    (chordDefect T y a b = 1 → κ a < κ y ∧ κ (y-b) < κ (a-b)) ∧
    (mirrorTrigger T κ y a b → κ a < κ y) := by
  have chord := R.chord y a b (by omega) (by omega) hb hya ha
  unfold mirrorSample at chord
  have raw : 0 < -(chordDefect T y a b : ℝ) + (κ y-κ a) + (κ (a-b)-κ (y-b)) := by
    unfold chordDefect
    push_cast
    linarith
  obtain ⟨cap, one⟩ := rounded_increment (R.rounded y hy (by omega))
    (R.pos a (by omega) ha) (R.rounded (a-b) (by omega) (by omega))
    (R.pos (y-b) (by omega) (by omega)) raw
  refine ⟨cap, one, ?_⟩
  rintro (h | ⟨h,cmp⟩)
  · exact (one h).1
  · rw [h] at raw
    push_cast at raw
    linarith

/-- A rising rounding error forces strictly more than two units of integer
threshold growth per degree. This includes the peak endpoint. -/
theorem heavy {z a : ℕ} (hz : D ≤ z) (hza : z < a) (ha : a ≤ E) (err : κ z < κ a) :
    T z + 2*(a-z) + 1 ≤ T a := by
  have slope := R.slope z a hz hza ha (Or.inr (err.le.trans (R.rounded a (by omega) ha)))
  unfold mirrorSample at slope
  have h : (T z : ℝ) + 2 * ((a:ℝ)-z) < T a := by linarith
  have bound : T z + 2*(a-z) < T a := by
    exact_mod_cast (show (T z : ℝ) + 2 * ((a-z : ℕ):ℝ) < T a by rwa [Nat.cast_sub hza.le])
  omega

/-- Exhaustion of Step 2.6 from the actual lower degrees. The same drop b
enters both the trigger and the Config II half-unit gap. -/
theorem trigger_orders {y z a b δ : ℕ}
    (hy : D < y) (hz : D ≤ z) (ya : y < a) (za : z < a) (ha : a ≤ E)
    (hb : 0 < b) (hby : b ≤ y-D) (err : κ z < κ a)
    (trig : mirrorTrigger T κ y a b)
    (rise : ∀ u v, D < u → u ≤ v → v ≤ E → T u + 2*(v-u) ≤ T v)
    (wdeg : T a + δ + z = T z + a + 3) (gdeg : T a + y ≤ T y + a + 3) :
    κ a < κ y ∧ (1:ℝ)/2 < κ y-κ z ∧
    ((y=z+1 ∧ a=y+1 ∧ T y=T z+3 ∧ T a=T y+2 ∧ δ=0) ∨
     (z=y+1 ∧ a=z+1 ∧ T z=T y+2 ∧ T a=T z+3 ∧ δ=1)) := by
  have ay := (R.defect hy ya ha hb hby).2.2 trig
  have heavy := R.heavy hz za ha err
  have dist : a ≤ z+2 := by omega
  have zy : z ≠ y := fun eq => (ne_of_lt (err.trans ay)) (congrArg κ eq)
  have unit (u : ℕ) (hu : D ≤ u) (uE : u+1 ≤ E) (side : D < u ∨ κ u ≤ 1) :
      2 < mirrorSample T κ (u+1) - mirrorSample T κ u := by
    simpa using R.slope u (u+1) hu (by omega) uE side
  refine ⟨ay, ?_⟩
  rcases lt_or_gt_of_ne zy with zy | yz
  · have mid : y=z+1 := by omega
    have last : a=y+1 := by omega
    have first := unit z hz (by omega) (Or.inr (err.le.trans (R.rounded a (by omega) ha)))
    rw [← mid] at first
    unfold mirrorSample at first
    have diff : T z+2 < T y := by exact_mod_cast (show (T z:ℝ)+2 < T y by linarith)
    have second := rise y a hy ya.le ha
    have dy : T y=T z+3 := by omega
    have da : T a=T y+2 := by omega
    have cv := R.chord y a 1 (by omega) (by omega) (by decide) ya ha
    rw [show y-1=z by omega, show a-1=y by omega] at cv
    unfold mirrorSample at cv
    rw [da, dy] at cv
    push_cast at cv
    exact ⟨by linarith, Or.inl ⟨mid,last,dy,da,by omega⟩⟩
  · have first := rise y z hy yz.le (by omega)
    have mid : z=y+1 := by omega
    have last : a=z+1 := by omega
    have dz : T z=T y+2 := by omega
    have da : T a=T z+3 := by omega
    refine ⟨?_, Or.inr ⟨mid,last,dz,da,by omega⟩⟩
    let x := y-b
    have earlier : 5 ≤ mirrorSample T κ (a-b) - mirrorSample T κ x := by
      have positive := R.pos x (by dsimp [x]; omega) (by dsimp [x]; omega)
      have rounded := R.rounded (a-b) (by omega) (by omega)
      rcases trig with one | ⟨zero,order⟩
      · have h : T (a-b) = T x+6 := by unfold chordDefect at one; dsimp [x]; omega
        simp only [mirrorSample,h,Nat.cast_add,Nat.cast_ofNat]
        linarith
      · have h : T (a-b) = T x+5 := by unfold chordDefect at zero; dsimp [x]; omega
        change κ (a-b) ≤ κ x at order
        simp only [mirrorSample,h,Nat.cast_add,Nat.cast_ofNat]
        linarith
    have xD : D ≤ x := by dsimp [x]; omega
    have xy : x < y := by dsimp [x]; omega
    have e : a-b=x+2 := by dsimp [x]; omega
    have c₁ := R.chord (x+1) z 1 (by omega) (by omega) (by decide) (by omega) (by omega)
    have c₂ : mirrorSample T κ (x+2)-mirrorSample T κ (x+1) ≤
        mirrorSample T κ z-mirrorSample T κ y := by
      by_cases eq : x+2=z
      · rw [eq, show x+1=y by omega]
      · simpa [show z-1=y by omega] using
          (R.chord (x+2) z 1 (by omega) (by omega) (by decide) (by omega) (by omega)).le
    rw [show x+1-1=x by omega, show z-1=y by omega] at c₁
    rw [e] at earlier
    have gap : 5 < 2*(mirrorSample T κ z-mirrorSample T κ y) := by linarith
    simp only [mirrorSample,dz,Nat.cast_add,Nat.cast_ofNat] at gap
    linarith

end MirrorSamples
end F4Support.SquareMQ
