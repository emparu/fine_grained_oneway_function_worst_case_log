/-!
# The maps

Three explicit maps on bit strings. Core Lean 4 only: this file imports nothing.

**Selector form, `plant k m`**, on `k + m + k * m` input bits. Input layout: a word `u` of `k`
bits, a selector `b` of `m` bits and a list `L` of `m` words of `k` bits. Output (`k * m`
bits): `L` with the word `u` written into every selected position, where the selector is
first forced to select at least two positions. The range is exactly the set of lists in
which some word occurs twice.

**Address form, `plantAddr w`**, on `4w + 2w·2^w` input bits. Input layout: a word `u` of `2w`
bits, two addresses `a` and `c` of `w` bits each (least significant bit first), and a list
`L` of `2^w` words of `2w` bits. Output: `L` with `u` written into the positions addressed by
`a` and `c` (if the two addresses coincide, the selector-form rule adds the first two
positions). Same range as the selector form with `k = 2w`, `m = 2^w`.

**Chain map, `chain k`**, on `2k` bits: the `2k - 1` differences of neighbouring bits,
followed by `x₀ ⊕ x_k ⊕ x_{2k-1}`. A linear permutation. The construction is Hiltgen's (1992);
that attribution is from memory and the paper was not consulted.
-/

namespace FGOWF

/-! ### Selector form -/

/-- Split a bit string into `m` consecutive words of `k` bits. -/
def chunks (k : Nat) : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | m + 1, s => s.take k :: chunks k m (s.drop k)

/-- At least two entries are `true`. -/
def two (b : List Bool) : Bool := decide (2 ≤ b.count true)

/-- Force at least two selected positions. -/
def fix (b : List Bool) : List Bool := if two b then b else true :: true :: b.drop 2

/-- Overwrite the selected words by `u`. -/
def overwrite (k : Nat) (u : List Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | c :: cs, L => (if c then u else L.take k) ++ overwrite k u cs (L.drop k)

/-- The planting map on `k + m + k * m` input bits. -/
def plant (k m : Nat) (s : List Bool) : List Bool :=
  overwrite k (s.take k) (fix ((s.drop k).take m)) (s.drop (k + m))

/-! ### Address form -/

/-- The selector with exactly the two positions `i` and `j`. -/
def pairSel (i j m : Nat) : List Bool := (List.range m).map (fun t => t == i || t == j)

/-- Value of a bit string, least significant bit first. -/
def val : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * val bs

/-- The selector addressed by two `w`-bit addresses. -/
def addrSel (w : Nat) (a c : List Bool) : List Bool := pairSel (val a) (val c) (2 ^ w)

/-- Rearrangement of an address-form input into a selector-form input. -/
def addrPre (w : Nat) (s : List Bool) : List Bool :=
  s.take (2 * w) ++ (addrSel w ((s.drop (2 * w)).take w) ((s.drop (3 * w)).take w)
    ++ s.drop (4 * w))

/-- The address form of the planting map, on `4w + 2w·2^w` input bits. -/
def plantAddr (w : Nat) (s : List Bool) : List Bool := plant (2 * w) (2 ^ w) (addrPre w s)

/-! ### Chain map -/

/-- Hiltgen's linear permutation of `2k` bits: the differences of neighbouring bits, then
`x₀ ⊕ x_k ⊕ x_{2k-1}`. -/
def chain (k : Nat) (s : List Bool) : List Bool :=
  (List.range (2 * k - 1)).map (fun i => xor (s.getD i false) (s.getD (i + 1) false))
    ++ [xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false)]

end FGOWF
