import Std

namespace F4Support.SquareMQ

def nextCoeff (m k t : Nat) (prev cur : Int) : Int :=
  (((m:Int)-k)*cur - ((m:Int)+k+1-t)*prev) / ((t:Int)+1)

def positiveRun (m k : Nat) : Nat → Nat → Int → Int → List Nat
  | 0, _, _, _ => []
  | fuel+1, t, prev, cur =>
      if cur > 0 then cur.toNat :: positiveRun m k fuel (t+1) cur (nextCoeff m k t prev cur)
      else []

/-- Executable first positive segment, used in the integer certificates. -/
def hilbertRow (m k : Nat) := positiveRun m k (m+1) 0 0 1

end F4Support.SquareMQ
