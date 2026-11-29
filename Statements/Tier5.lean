import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Statements.Circuits
import Statements.Maps

/-!
# The main theorems: a superconstant inversion gap in the worst case (Tier 5)

This is the problem statement. The two propositions below mention only the definitions of
`Statements/Circuits.lean` (programs, circuits, `Computes`, `Inverts`) and
`Statements/Maps.lean` (`plant`, `plantAddr`), together with Mathlib's real numbers, real
powers and the filter `atTop` ("for all sufficiently large `w`"). They are proved in
`Proofs/Tier5.lean` with no hypotheses.

Notation in the docstrings: `m = 2^w` words of `2w` bits, `n = 2w·m` output bits.

What the statements say: the map has a circuit with a linear number of gates, and every
circuit that inverts it on all of its outputs has more than `n·(w^σ − c)/12` gates, for some
fixed `σ > 0` and all large `w`. Since `w` is about `log₂ n`, the ratio of the two sizes grows
like a power of `log n`.

What they do not say, and what is therefore not formalized:

* nothing about inverters that succeed only on a fraction of outputs, or that use random bits;
* nothing about a matching upper bound for inverters (sorting gives `O(n log n)` gates);
* the passage from `w` to the input length `N` (the asymptotic reading `Ω(N (log N)^σ)`);
* the value of `σ`, which comes from the upstream proof and is only asserted to be positive.
-/

open Filter

namespace FGOWF.Statements

/-- **Main theorem, selector form.** There is `σ > 0` such that for all large `w`, with
`m = 2^w`, `n = 2w·m` and `N = 2w + m + n`:

1. the map `plant (2w) m : {0,1}^N → {0,1}^n` has a circuit with `6n + 3m + 4` gates;
2. some circuit inverts it on all of its outputs, so 3 is not vacuous;
3. every circuit `G` (a straight-line program over all binary gates, with any outputs) that
   inverts it on all of its outputs satisfies `n · (w^σ − 200) < 12 · size G`.

Proved as `FGOWF.Proofs.tier5_selector`. -/
def Tier5Selector : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop,
    (∃ F : MCircuit, F.Computes (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w))
        ∧ F.size = 6 * (2 * w * 2 ^ w) + 3 * 2 ^ w + 4)
    ∧ (∃ G : MCircuit,
        G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w)))
    ∧ ∀ G : MCircuit,
        G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w)) →
        ((2 * w * 2 ^ w : ℕ) : ℝ) * ((w : ℝ) ^ σ - 200) < 12 * (G.size : ℝ)

/-- **Main theorem, address form.** There is `σ > 0` such that for all large `w`, with
`m = 2^w`, `n = 2w·m` and `N = 4w + n`:

1. the map `plantAddr w : {0,1}^N → {0,1}^n` has a circuit with `8n + 7m + 2w + 4` gates;
2. some circuit inverts it on all of its outputs, so 3 is not vacuous;
3. every circuit `G` that inverts it on all of its outputs satisfies
   `n · (w^σ − 250) < 12 · size G`.

Proved as `FGOWF.Proofs.tier5_address`. -/
def Tier5Address : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop,
    (∃ F : MCircuit, F.Computes (4 * w + 2 * w * 2 ^ w) (plantAddr w)
        ∧ F.size = 8 * (2 * w * 2 ^ w) + 7 * 2 ^ w + 2 * w + 4)
    ∧ (∃ G : MCircuit, G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w))
    ∧ ∀ G : MCircuit,
        G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w) →
        ((2 * w * 2 ^ w : ℕ) : ℝ) * ((w : ℝ) ^ σ - 250) < 12 * (G.size : ℝ)

end FGOWF.Statements
