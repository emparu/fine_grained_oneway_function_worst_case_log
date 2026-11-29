# Towards a polynomial gap: an approach that is not proved

**Status: open.** Nothing in this document is formalized except where it says so, and the
polynomial gap it aims at is **not proved**. It is conditional on a Boolean circuit lower bound for
matrix multiplication that nobody knows how to prove. This document records the approach, what it
would need, and where the attempt to supply that need stopped.

Notation: circuits are straight-line programs over all binary gates, size is the number of gates, and
an *inverter* for a map `f` is a circuit that returns a preimage for every point of the range of `f`
(worst case, deterministic).

## 1. Why the planting maps cannot give more

Sorting inverts both planting maps with `O(n log n)` gates, so their gap is at most logarithmic. The
Lean proof of Theorem 2.2 cannot be scaled either: its source only resists networks of size `C·N` for
a constant `C`, and its transfer step saves a power of the address length. A polynomial gap needs a
different map and a different source of hardness.

## 2. The map: a universal circuit

Let `U_s(p, x)` be Valiant's universal circuit: it evaluates the circuit with `s` gates described
by `p` on the input `x`, with `O(s log s)` inputs and gates. Define

    E_s(p, x) = (p, U_s(p, x)).

`E_s` is explicit and has `O(s log s)` gates. It is as hard to invert as any map of size `s`:
an inverter for `E_s` gives, for each fixed program `p`, an inverter for `x ↦ U_s(p, x)` with
`2P + M` more gates (`P` program bits, `M` output bits). This hardwiring step is proved in Lean
(`Statements/Hardwiring.lean`, `Proofs/Hardwiring.lean`); Valiant's construction is cited and not
formalized.

So some explicit map reaches a polynomial gap exactly when `E_s` does. Write

    I(s) = the least S such that every map with s gates has an inverter with at most S gates.

A polynomial gap for `E_s` at infinitely many sizes is the statement `I(s) > s^(1+δ)` for some
`δ > 0` and infinitely many `s`.

## 3. The transfer: cheap inversion would make other things cheap

Suppose, to the contrary, that `I(s) ≤ s^(1+δ)` for all large `s`. Then:

1. **Existential tests.** If `φ(u, y)` has `v` gates, the predicate `∃y φ(u, y)` has a circuit with
   `I(O(v)) + O(v)` gates: invert `(u, y) ↦ (u, φ(u, y))` at the point `(u, 1)` and evaluate `φ`
   at `u` and the returned `y`. This uses the Lean theorem `InverterGivesRangeDecider` (an inverter
   with `G` gates for a map with `F` gates gives a range decider with `G + F + N + 4n + 1` gates);
   the rest of the step is a paper argument.
2. **Batches.** If the map `(x, i) ↦ g(x)_i` has `c` gates and `g` has `M` outputs, then `g` itself
   has at most `I(O(s₁))` gates with `s₁ = I(c + O(M)) + O(c + M)`. Under the assumption this is
   `O((c + M)^((1+δ)²))`.
3. **Small space.** A computation in time `n^c` and space `n^o(1)` is, by the speed-up of
   Nepomnjaščiĭ and Kannan, an `O(n)`-gate test under `2⌊c⌋ + 2` alternating quantifiers, which
   step 1 removes one at a time. Under the assumption such problems get circuits with
   `n^(1+O(δ))` gates (compare Murray–Williams, CCC 2017, Corollary 23).

Applied to `n × n` matrix multiplication over F_2, where one output entry `(A, B, i, j) ↦ (AB)_ij`
costs `O(n)` gates and there are `M = n²` outputs on `2n²` input bits, step 2 gives Boolean circuits
for the whole product with

    O(n^(2(1+δ)²)) gates.

Steps 1 to 3 are elementary and their ingredients are published, but they are paper arguments with
only toy checks.

## 4. What the approach requires

**The dichotomy.** For every `δ > 0`, either `I(s) > s^(1+δ)` for infinitely many `s` (a polynomial
gap for `E_s` at infinitely many sizes), or Boolean circuits multiply `n × n` matrices over F_2 with
`O(n^(2(1+δ)²))` gates.

**What would close it.** A lower bound

    every Boolean circuit for n × n matrix multiplication over F_2 has at least n^(2+ε) gates

for some `ε > 0`. It would give `I(s) > s^(1+δ)` for infinitely many `s`, for every `δ` with
`(1 + δ)² < 1 + ε/2`, that is, every exponent `1 + δ` below `√(1 + ε/2)`.

What that conclusion would and would not be:

* a polynomial gap in the worst case, at infinitely many sizes that are not named, for the explicit
  map `E_s`; it rules out inverter families of size `O(N^(1+δ))`;
* not average-case hardness, so not a one-way function in the usual sense;
* the hypothesis is itself a polynomially superlinear lower bound for unrestricted Boolean circuits
  on an explicit function (`N^(1+ε/2)` gates on `N = 2n²` bits). The best known bounds for explicit
  functions are about `3.1·N`. So the approach moves the difficulty into one clean statement; it
  does not remove it.

## 5. Why the 9/4 theorem does not supply the bound

The 9/4 preprint proves that **formal** arithmetic circuits for matrix multiplication need about
`n^(9/4)/2` multiplications, over every field. Its bound is on tensor rank. Over F_2 that gives the
same bound for circuits whose AND gates multiply affine functions of the inputs (*level-one*
circuits): if `L` is their least number of AND gates and `R` the rank, `R/2 ≤ L ≤ R`. An unrestricted
Boolean circuit can do better in principle, and no transfer is known.

* **The step is an open problem.** Over an infinite field, Strassen's theorem says level-one circuits
  are optimal for quadratic maps; the preprint's Lemma 2.4 is a truncation of that kind. Over F_2,
  Boyar and Find ([arXiv:1407.6169](https://arxiv.org/abs/1407.6169), 2018 version, Section 4) list
  the finite-field analogue as open; Mirwald and Schnorr proved it for one and two quadratic forms.
  For matrix multiplication a weak form suffices: `μ ≥ L^γ` for some `γ > 8/9`, where `μ` is the
  unrestricted AND count.
* **Why the formal argument stops.** It follows only the degree-2 part of each gate. Over F_2,
  `x² = x`, and the product rule for that part picks up five extra terms, among them an entrywise
  product of coefficient matrices whose rank can square. Put differently: the degree-2 part of every
  gate is fixed by the circuit's values on inputs with at most two ones, and on those inputs the
  matrix product costs only `n² + n + ⌈log₂ n⌉ − 1` AND gates. So **no argument that reads only
  degree-2 parts can prove more than `n² + O(n)`.** A proof has to use inputs with three or more ones.

### What could be proved (paper, checked by a second agent on small cases)

Each needs a restriction on the circuit, so none of them gives the bound for unrestricted circuits.

* **Lemma Q.** If `f`, `g` and `fg` all have degree at most 2, then `fg` is `0`, `f`, `g`,
  `f ⊕ g ⊕ 1`, or a product of two affine functions. The proof uses the minimum-weight words of the
  Reed–Muller code RM(2, m).
* **Theorem 1.** A circuit whose AND gates all have degree at most 2 can be replaced by a level-one
  circuit with no more AND gates.
* **Theorem 2.** For `c` quadratic outputs, independent modulo affine functions: `μ ≥ min(L, c + 1)`,
  and `μ ≥ min(L, c + 2)` if no output combination is a single product plus an affine function.
* **Theorem 3 (bounded sharing).** For bilinear outputs of rank `R`:
  `R ≤ 2μ + Σ (number of variables both inputs of a gate depend on)`. For matrix multiplication this
  gives `n^(2+ε)` while the average sharing stays below about `n^(1/4−ε)`.
* **Unrestricted facts.** `R ≤ μ²` (so only the trivial `μ ≥ n²` for matrix multiplication), and
  if the inputs of the AND gates are linearly independent, the circuit is no better than level-one.

So a circuit that beat the rank bound would need gates of degree 3 or more, linearly dependent gate
inputs, and heavy sharing of variables.

### Small cases (SAT solver, CryptoMiniSat 5.18.0; no proof certificates checked)

On 17 small bilinear maps over F_2 the unrestricted optimum equalled the level-one optimum in every
finished case. Thirteen are forced by Theorem 2. The informative ones: two random 3+3→3 maps (equal),
multiplication in GF(8) (`μ = L = 6`; Theorem 2 gives 5, and a search over the remaining form with 5
gates found no circuit), and 2 × 2 matrix multiplication (`L = 7`, `μ` is 6 or 7; the decisive search
timed out). This is evidence that `μ = L`, not a proof.

## 6. Summary

| Step | Status |
|---|---|
| `E_s` is as hard to invert as any map of size `s` (hardwiring) | Lean; Valiant's universal circuit cited |
| Cheap inversion ⇒ cheap existential tests, batches, small-space problems | paper argument; one step uses a Lean theorem |
| Dichotomy: polynomial gap for `E_s` at infinitely many sizes, or MM over F_2 in `O(n^(2(1+δ)²))` gates | paper argument |
| Boolean lower bound `n^(2+ε)` for MM over F_2 | **open**; not implied by the 9/4 theorem |
| Formal → Boolean transfer for matrix multiplication | **open** (finite-field Strassen); proved only under the restrictions above |
