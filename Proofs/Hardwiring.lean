import Statements.Hardwiring
import Proofs.FGOWF.Complete

/-!
# Proof of the statement in `Statements/Hardwiring.lean`

The work is in `Proofs/FGOWF/Complete.lean` (`inverter_of_program`).
-/

namespace FGOWF.Proofs

theorem hardwiring : Statements.Hardwiring :=
  fun P n M hM U E hE hU p hp G hG => FGOWF.inverter_of_program P n M hM U E hE hU p hp G hG

end FGOWF.Proofs

#print axioms FGOWF.Proofs.hardwiring
