import Statements.Linear
import Proofs.FGOWFUp.LinearInverse

/-!
# Proofs of the statements in `Statements/Linear.lean`

The work is in `Proofs/FGOWFUp/LinearInverse.lean` (`inverse_feedbackAtMost`,
`inverse_of_acyclic`).
-/

universe u

namespace FGOWF.Proofs

theorem feedback_inverse_closed : Statements.FeedbackInverseClosed.{u} := by
  intro K _ h A hA S hS
  exact FGOWFUp.Linear.inverse_feedbackAtMost A hA S hS

theorem acyclic_inverse_has_feedback : Statements.AcyclicInverseHasFeedback.{u} := by
  intro K _ h A hA S hS
  exact FGOWFUp.Linear.inverse_of_acyclic A hA S hS

end FGOWF.Proofs

#print axioms FGOWF.Proofs.feedback_inverse_closed
#print axioms FGOWF.Proofs.acyclic_inverse_has_feedback
