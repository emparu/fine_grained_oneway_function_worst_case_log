import Statements.ConstantFactor
import Proofs.FGOWF.Feeble

/-!
# Proof of the statement in `Statements/ConstantFactor.lean`

The work is in `Proofs/FGOWF/Feeble.lean` (`feeble_gap`, `chain_inverter_exists`). The forward
circuit whose existence is asserted is the explicit `chainCircuit` of that file.
-/

namespace FGOWF.Proofs

theorem constant_factor_gap : Statements.ConstantFactorGap := by
  intro k hk
  obtain ⟨hF, hsz, hlb⟩ := FGOWF.feeble_gap k hk
  exact ⟨⟨chainCircuit k, hF, hsz⟩, FGOWF.chain_inverter_exists k (by omega), hlb⟩

end FGOWF.Proofs

#print axioms FGOWF.Proofs.constant_factor_gap
