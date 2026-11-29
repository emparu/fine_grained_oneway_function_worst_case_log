import Proofs.FGOWF.Forward
import Proofs.FGOWF.AddressForward
open FGOWF

/-- all bit strings of length `n` -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap (fun s => [false :: s, true :: s])

def checkAll (k m : Nat) : Bool :=
  (allBits (k + m + k * m)).all (fun s => (plantCircuit k m).eval s == plant k m s)

#eval checkAll 2 2
#eval checkAll 1 2
#eval checkAll 2 3
#eval checkAll 1 4
#eval checkAll 3 3
#eval checkAll 2 4
#eval (plantCircuit 4 4).size

/-! ### The address form -/

/-- Exhaustive check of the address-form circuit against the map. -/
def checkAddrAll (w : Nat) : Bool :=
  (allBits (4 * w + 2 * w * 2 ^ w)).all (fun s => (plantAddrCircuit w).eval s == plantAddr w s)

/-- Pseudo-random bits from a linear congruential generator. -/
def lcgBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, seed =>
    let s' := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    (s' / 2 ^ 33 % 2 == 1) :: lcgBits n s'

/-- Check on `cnt` pseudo-random inputs. -/
def checkAddrSample (w cnt : Nat) : Bool :=
  (List.range cnt).all (fun i =>
    let s := lcgBits (4 * w + 2 * w * 2 ^ w) (i + 1)
    (plantAddrCircuit w).eval s == plantAddr w s)

/-- Check on every pair of addresses, each with `cnt` pseudo-random words and lists. -/
def checkAddrPairs (w cnt : Nat) : Bool :=
  (List.range (2 ^ w)).all (fun i => (List.range (2 ^ w)).all (fun j =>
    (List.range cnt).all (fun r =>
      let rnd := lcgBits (2 * w + 2 * w * 2 ^ w) (1000 * i + 37 * j + r + 1)
      let s := rnd.take (2 * w) ++ (natBits w i ++ (natBits w j ++ rnd.drop (2 * w)))
      (plantAddrCircuit w).eval s == plantAddr w s)))

#eval checkAddrAll 1
#eval checkAddrSample 2 2000
#eval checkAddrPairs 2 40
#eval checkAddrSample 3 200
#eval checkAddrPairs 3 4
#eval (plantAddrCircuit 2).size
#eval (plantAddrCircuit 3).size
