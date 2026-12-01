import F4Proofs.Ranks.PeakCertificate

namespace F4Support.SquareMQ

namespace CurvatureCertificate

/-- The finite positive-term logarithm expression used in L1.2. -/
def lowerD {K : Type*} [Field K] (g u : K) (terms : ℕ) : K :=
  let w := 1 + u/2
  let h := g/w
  2*(∑ n ∈ Finset.range terms, h^(2*n+1 : ℕ)/(2*(n:K)+1)) +
    h*u/(w*(1-h^2))

structure Bracket where
  left : ℚ
  right : ℚ
  cube₁ : ℚ
  cube₂ : ℚ
  root : ℚ

structure Regime where
  kMin : ℕ
  uMax : ℚ
  lambda : ℚ
  alphaSq : ℚ
  alphaUpper : ℚ
  invSqrtUpper : ℚ
  cut : ℚ
  intervals : List Bracket

def checkInterval (u l : ℚ) (b : Bracket) : Bool :=
  let g := b.right
  let den := 1-g^2
  decide (0 < b.left ∧ b.left < g ∧ g < 1 ∧
    0 ≤ b.cube₁ ∧ 0 ≤ b.cube₂ ∧ 0 ≤ b.root ∧
    2*l^2*g ≤ b.cube₁^3*den^2 ∧ 4*l*g^2 ≤ b.cube₂^3*den^4 ∧
    b.cube₂*u+2*u/den ≤ b.root^2 ∧ b.cube₁+b.root < lowerD b.left u 18)

def covers (left : ℚ) : List Bracket → Bool
  | [] => left == 89/100
  | b :: bs => left == b.left && covers b.right bs

def checkRegime (r : Regime) : Bool :=
  match r.intervals.head? with
  | none => false
  | some first =>
    let g : ℚ := 89/100
    let w := 1+r.uMax/2
    let h := g/w
    let phi (v : ℚ) := v*(v+r.invSqrtUpper)/(1-v^2)^2
    decide (0 ≤ r.alphaUpper ∧ r.alphaSq ≤ r.alphaUpper^2 ∧ r.alphaUpper < g ∧
      (g-r.alphaUpper)^3*(2*g) > r.lambda*w^3*(1-h^2)^2 ∧
      0 ≤ r.invSqrtUpper ∧ 1/(r.kMin:ℚ) ≤ r.invSqrtUpper^2 ∧
      2*r.cut^4 ≥ r.lambda*(1-r.cut^2)^2 ∧
      2*first.left^4 ≤ r.lambda*(1-first.left^2)^2 ∧
      (1+r.uMax)/w^2 > phi (2/5) ∧ lowerD (2/5) r.uMax 10/(4/5) > phi r.cut) &&
      covers first.left r.intervals && r.intervals.all (checkInterval r.uMax r.lambda)

def regimes : List Regime :=
  [⟨1, 1/8, 1/8, 0, 0, 1, 22361/50000,
    [⟨559/1250, 49/100, 29821/100000, 3557/5000, 64647/100000⟩,
     ⟨49/100, 29/50, 34527/100000, 11921/12500, 8803/12500⟩,
     ⟨29/50, 71/100, 11213/25000, 16093/10000, 41991/50000⟩,
     ⟨71/100, 41/50, 62039/100000, 307899/100000, 21429/20000⟩,
     ⟨41/50, 89/100, 43167/50000, 37267/6250, 69783/50000⟩]⟩,
   ⟨2, 1/11, 2/11, 21/121, 2083/5000, 70711/100000, 12033/25000,
    [⟨4813/10000, 11/20, 10531/25000, 97593/100000, 5911/10000⟩,
     ⟨11/20, 13/20, 5051/10000, 35079/25000, 66513/100000⟩,
     ⟨13/20, 19/25, 16387/25000, 236307/100000, 80329/100000⟩,
     ⟨19/25, 17/20, 90033/100000, 222911/50000, 102981/100000⟩,
     ⟨17/20, 89/100, 6927/6250, 168899/25000, 61007/50000⟩]⟩,
   ⟨3, 1/14, 1/4, 7/16, 2067/3125, 7217/12500, 51109/100000,
    [⟨511/1000, 29/50, 6851/12500, 30039/25000, 54873/100000⟩,
     ⟨29/50, 17/25, 33251/50000, 1769/1000, 62617/100000⟩,
     ⟨17/25, 77/100, 83433/100000, 278437/100000, 74149/100000⟩,
     ⟨77/100, 21/25, 26651/25000, 113643/25000, 89997/100000⟩,
     ⟨21/25, 87/100, 122543/100000, 300333/50000, 3151/3125⟩,
     ⟨87/100, 89/100, 68523/50000, 150251/20000, 3457/3125⟩]⟩]

end CurvatureCertificate

open CurvatureCertificate

/-- The Gershgorin comparison, both Regime A tests and all sixteen Regime B
    intervals, with explicit rational enclosures for each radical. -/
theorem curvature_brackets : regimes.all checkRegime = true := by decide +kernel

private def rayleighTest (k : ℕ) : Bool :=
  let u : ℚ := 1/k
  let p := 2/7*(1-u)^3 + 2/5*u*(1-u)^2 + 1/2*u*(1-u)
  let r := (1+u)*(2+u)*(2-7/2*u)/6
  decide (0 < p ∧ r ≥ 0 ∧ (7+u)*(1-u)*p^2 > r^2)

theorem rayleigh_numeric_bounds :
    (List.range' 2 8).all rayleighTest = true ∧
    (7*(723/2800)^2 : ℚ) > 4/9 := by decide +kernel

theorem small_span_base_cases :
    [(1,13),(2,18),(3,23)].all (fun (k,lim) =>
      (List.range' (k+2) (lim-k-1)).all (fun m =>
        decide ((hilbertRow m k).length ≤ (hilbertRow m (k+1)).length+1))) = true := by decide +kernel

end F4Support.SquareMQ
