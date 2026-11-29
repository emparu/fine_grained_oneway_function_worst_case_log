import Statements.Circuits
import Statements.Maps

/-!
# Statement: a constant-factor inversion gap with no input from the preprints

Core Lean 4 only. Proved in `Proofs/ConstantFactor.lean`. The proof is a dependency count
and uses nothing from the November 2026 preprints or the upstream repositories.

This is a gap by a constant factor (`2k + 1` gates forward, `3k - 2` gates to invert). It is
below every tier of the task, which asks for a gap that grows with the input length.
-/

namespace FGOWF.Statements

/-- **Constant-factor gap.** For `k ≥ 2` the map `chain k` on `2k` bits

1. has a circuit with `2k + 1` gates;
2. has an inverter, so the bound in 3 is not vacuous;
3. is such that every circuit inverting it on all outputs has at least `3k - 2` gates.

Proved as `FGOWF.Proofs.constant_factor_gap`. -/
def ConstantFactorGap : Prop :=
  ∀ k : Nat, 2 ≤ k →
    (∃ F : MCircuit, F.Computes (2 * k) (chain k) ∧ F.size = 2 * k + 1)
    ∧ (∃ G : MCircuit, G.Inverts (2 * k) (2 * k) (chain k))
    ∧ ∀ G : MCircuit, G.Inverts (2 * k) (2 * k) (chain k) → 3 * k ≤ G.size + 2

end FGOWF.Statements
