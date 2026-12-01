import F4Proofs.Closure.RowAlgorithm

namespace F4Support.SquareMQ

/-- Entry w is the threshold at the w-th degree after the lower cutoff. -/
def rowThresholds (row : List Nat) (D span : Nat) : List Nat :=
  0 :: (List.range' 1 span).map fun w =>
    let e := D+w
    let height := row[e]?.getD 0
    e - row.findIdx (fun h => height ≤ h)

def rowEntry (xs : List Nat) (i : Nat) := xs[i]?.getD 0

/-- Largest permitted value at x given the bounds at all larger offsets. -/
def precedingBound (ts later : List Nat) (x : Nat) : Nat :=
  let initial := min (rowEntry ts x) (later.head?.getD (rowEntry ts x))
  let bound := (List.range later.length).foldl (fun best k =>
    let b := k+1
    (List.range x).foldl (fun v r =>
      let y := b+r
      min v (rowEntry later k - rowEntry ts y + rowEntry ts (y-b))) best) initial
  bound

/-- Fill the proposed exponent bounds from the largest offset down. -/
def exponentBounds (ts : List Nat) : List Nat :=
  (List.range ts.length).reverse.foldl (fun later x => precedingBound ts later x :: later) []

def dimensionThresholds (m k : Nat) : List Nat :=
  let row := hilbertRow m k
  let D := (hilbertRow m (k+1)).length-1
  rowThresholds row D (row.length-1-D)

/-- Compression is the only inequality not guaranteed by construction.
    The first possible test has a=2 and y=1. -/
def checkPrefixRow (m k : Nat) : Bool :=
  let ts := dimensionThresholds m k
  let bs := exponentBounds ts
  (List.range' 2 (ts.length-2)).all fun a =>
    (List.range' 1 (a-1)).all fun y =>
      decide (rowEntry ts y + (a-y) ≤ rowEntry bs a)

/-- Orders one through m-1 are exactly the proper nonempty prefixes.
    The top order zero uses the previously proved last-variable bound. -/
def checkDimension (m : Nat) := (List.range' 1 (m-1)).all (checkPrefixRow m)

end F4Support.SquareMQ
