import F4Proofs.Closure.RowAlgorithm

namespace F4Support.SquareMQ

/-- One line of the unfiltered finite T10 alert list in §6.2. -/
structure T10Alert where
  m : Nat
  k : Nat
  A : Nat
  q : Nat
  D4 : Nat
  deriving DecidableEq, Repr

inductive AlertResult
  | rankCheck
  | gapCheck
  | failed
  deriving DecidableEq, Repr, Inhabited

private def beforeEntry (row : List Nat) (i : Nat) : Nat := if i = 0 then 0 else row[i-1]?.getD 0

private def firstGE (row : List Nat) (maxPos height : Nat) :=
  (row.take (maxPos+1)).findIdx? (fun value => height ≤ value)

/-- Scan successive values of h₂ with their immediate neighbours. At the
    final entry the numerator uses the same entry, implementing min(b+1,D₃). -/
private def checkRatios (ky kz top bottom : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | _+1, _, [] => false
  | n+1, prev, v :: rest =>
      let den := bottom + prev
      let num := top + rest.head?.getD v
      decide (0 < den ∧ kz*num ≤ ky*den) && checkRatios ky kz top bottom n v rest

/-- Check (6.1b) by integer cross multiplication or check the upper bound on
    the gap by exact rational arithmetic. Missing entries cause failure. -/
def verifyAlert (alert : T10Alert) : AlertResult := Id.run do
  let h := (hilbertRow alert.m alert.k)
  let h1 := (hilbertRow alert.m (alert.k+1))
  let h2 := (hilbertRow alert.m (alert.k+2))
  let h3 := (hilbertRow alert.m (alert.k+3))
  let D := h1.length-1
  let D2 := h2.length-1
  let D3 := h3.length-1
  if alert.A < 3 || h.isEmpty || h1.isEmpty || h2.isEmpty || h3.isEmpty ||
      (hilbertRow alert.m (alert.k+4)).length ≠ alert.D4+1 || D+alert.A ≥ h.length then
    return .failed
  let Y := h[D+alert.A-2]?.getD 0
  let Z := h[D+alert.A-1]?.getD 0
  let some py := firstGE h D Y | return .failed
  let some pz := firstGE h D Z | return .failed
  let ky := Y - beforeEntry h py
  let kz := Z - beforeEntry h pz
  let some q := firstGE h1 D2 ky | return .failed
  if ky = 0 || kz = 0 || q ≠ alert.q || q < 2 || q > D then return .failed
  let r := q-1
  let direct := checkRatios ky kz (h1[r]?.getD 0) (beforeEntry h1 r) (min r D3+1) 0 h2
  if direct then return .rankCheck
  let mut lower : Rat := 0
  if D2+1 ≤ pz && pz+1 ≤ D then
    let den := h1[pz+1]?.getD 0
    let hAt := h1[pz]?.getD 0
    if den = 0 || hAt < kz then return .failed
    lower := max lower (1 - ((hAt:Rat)-kz)/den)
  if D2+2 ≤ pz then
    let den := beforeEntry h1 pz
    if den = 0 then return .failed
    lower := max lower ((kz:Rat)/den)
  let mut upper : Rat := 1
  if D2+2 ≤ py then
    let den := h1[py]?.getD 0
    if den = 0 then return .failed
    upper := min upper ((ky:Rat)/den)
  return if upper-lower ≤ 1/2 then .gapCheck else .failed

def recordedAlerts : List T10Alert :=
  [⟨77, 1, 3, 31, 28⟩, ⟨96, 1, 3, 39, 36⟩, ⟨137, 1, 4, 58, 54⟩,
   ⟨139, 1, 4, 58, 54⟩, ⟨164, 1, 4, 69, 66⟩, ⟨221, 2, 3, 92, 88⟩,
   ⟨238, 2, 3, 99, 96⟩, ⟨257, 2, 3, 108, 104⟩, ⟨276, 2, 3, 116, 113⟩,
   ⟨297, 2, 3, 125, 122⟩, ⟨418, 3, 3, 177, 174⟩, ⟨454, 3, 3, 194, 190⟩,
   ⟨473, 3, 3, 202, 199⟩, ⟨492, 3, 3, 211, 207⟩, ⟨511, 3, 3, 219, 216⟩,
   ⟨532, 3, 3, 229, 226⟩, ⟨595, 4, 3, 254, 250⟩, ⟨648, 4, 3, 278, 275⟩,
   ⟨684, 4, 3, 295, 291⟩, ⟨703, 4, 3, 303, 300⟩, ⟨722, 4, 3, 312, 309⟩,
   ⟨741, 4, 3, 321, 317⟩, ⟨760, 4, 3, 330, 326⟩, ⟨800, 4, 3, 348, 345⟩,
   ⟨882, 4, 3, 386, 383⟩, ⟨936, 5, 3, 407, 403⟩, ⟨955, 5, 3, 415, 412⟩,
   ⟨974, 5, 3, 424, 420⟩, ⟨993, 5, 3, 433, 429⟩, ⟨1012, 5, 3, 442, 438⟩,
   ⟨1071, 5, 3, 469, 466⟩, ⟨1111, 5, 3, 487, 484⟩, ⟨1123, 6, 3, 488, 484⟩,
   ⟨1132, 5, 3, 497, 494⟩, ⟨1159, 6, 3, 505, 501⟩, ⟨1330, 6, 3, 584, 581⟩,
   ⟨1450, 6, 3, 640, 637⟩, ⟨1471, 6, 3, 649, 647⟩, ⟨1619, 7, 3, 713, 710⟩,
   ⟨1678, 7, 3, 741, 738⟩, ⟨1693, 8, 3, 742, 739⟩, ⟨1718, 7, 3, 759, 756⟩,
   ⟨1767, 8, 3, 777, 773⟩, ⟨1779, 7, 3, 788, 785⟩, ⟨1843, 8, 3, 812, 809⟩,
   ⟨1862, 8, 3, 821, 818⟩, ⟨2100, 8, 3, 932, 929⟩, ⟨2279, 10, 3, 1004, 1001⟩,
   ⟨2622, 11, 3, 1158, 1155⟩]

/-- Counts for the recorded input, evaluated by the certificate check. -/
def alertTotals : Nat × Nat × Nat :=
  let outcomes := recordedAlerts.map verifyAlert
  (outcomes.count .rankCheck, outcomes.count .gapCheck, outcomes.count .failed)

#guard alertTotals == (40, 9, 0)

end F4Support.SquareMQ
