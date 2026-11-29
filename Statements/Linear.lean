import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear circuits and feedback systems, and the cost of inverting a matrix in that model

The definitions in the namespace `FGOWFUp.Linear` are copied verbatim (except the unused
`complexity`) from `lean/ComparatorChallenges/ExactFourier.lean` of github.com/openai/math
(commit 3344da5, Apache-2.0), the comparator statement of "The logarithmic exponent of finite
Fourier transforms"; only the namespace differs. That paper's lower bound (Theorem 1.2,
`FourierComplexityTheorem`) holds for regular feedback systems.

The two propositions at the end of this file are new, and are proved in `Proofs/Linear.lean`.
The first says that if `A` is invertible and is realized with `s` states, then `A⁻¹` is
realized with `s + 2h` states. The second combines this with the fact that an acyclic circuit
with `s` gates is a regular feedback system with `s` states. So a lower bound of that kind
for `A⁻¹` is also a lower bound for circuits computing `A`, minus `2h`: the method cannot
certify that a linear map is cheap and its inverse expensive.
-/

namespace FGOWFUp.Linear

/-- A binary linear gate over two previously available wires. -/
structure BinaryGate (K W : Type*) where
  left : W
  right : W
  leftCoeff : K
  rightCoeff : K

def BinaryGate.eval {K W : Type*} [Semiring K] (g : BinaryGate K W) (v : W → K) : K :=
  g.leftCoeff * v g.left + g.rightCoeff * v g.right

/-- Outputs may select and scale a wire, or output zero. -/
inductive Readout (K W : Type*) where
  | zero
  | scaled (coeff : K) (wire : W)

def Readout.eval {K W : Type*} [Semiring K] (z : Readout K W) (v : W → K) : K :=
  match z with
  | .zero => 0
  | .scaled c w => c * v w

/-- A straight-line program of precisely the displayed number of binary gates. -/
inductive Program (K I : Type*) : ℕ → Type _ where
  | nil : Program K I 0
  | step {r : ℕ} (p : Program K I r) (g : BinaryGate K (I ⊕ Fin r)) : Program K I (r + 1)

namespace Program

variable {K I : Type*} [Semiring K]

/-- Evaluation of the stored registers, with the newest value in register zero. -/
def value : {r : ℕ} → Program K I r → (I → K) → Fin r → K
  | _, .nil, _ => Fin.elim0
  | _, .step p g, x => Fin.cases (g.eval (Sum.elim x (p.value x))) (p.value x)

end Program

/-- A program together with its readouts. -/
structure Circuit (K I O : Type*) (s : ℕ) where
  program : Program K I s
  output : O → Readout K (I ⊕ Fin s)

namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

def eval (p : Circuit K I O s) (x : I → K) (o : O) : K :=
  (p.output o).eval (Sum.elim x (p.program.value x))

noncomputable def matrix (p : Circuit K I O s) : Matrix O I K := by
  classical
  exact fun o i => p.eval (Pi.single i 1) o

end Circuit

/-- Exact realization with at most the given number of gates. -/
def RealizableAtMost {K I O : Type*} [Semiring K] (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ p : Circuit K I O s, p.matrix = M

-- (`complexity`, unused here, omitted)

section FeedbackModel

open Matrix
noncomputable section

/-- A binary linear system with feedback, with inputs indexed by `I`, outputs
indexed by `O` and `s` simultaneous state equations. -/
structure Feedback (K I O : Type*) (s : ℕ) where
  equation : Fin s → BinaryGate K (I ⊕ Fin s)
  output : O → Readout K (I ⊕ Fin s)

namespace Feedback

variable {K I O : Type*} [Field K] {s : ℕ}

/-- The coefficient row of a binary equation, adding the coefficients when
both incoming wires have the same source. -/
def gateRow {W : Type*} (g : BinaryGate K W) : W → K := by
  classical
  exact Pi.single g.left g.leftCoeff + Pi.single g.right g.rightCoeff

/-- Zero or one weighted source at an output. -/
def readRow {W : Type*} (g : Readout K W) : W → K := by
  classical
  exact g.casesOn 0 (fun c w => Pi.single w c)

variable (F : Feedback K I O s)

/-- The coefficient of state `j` in the equation for state `i`. -/
def stateMatrix : Matrix (Fin s) (Fin s) K := fun i j => gateRow (F.equation i) (.inr j)

/-- The coefficient of input `j` in the equation for state `i`. -/
def inputMatrix : Matrix (Fin s) I K := fun i j => gateRow (F.equation i) (.inl j)

/-- State-to-output readout. -/
def readState : Matrix O (Fin s) K := fun o j => readRow (F.output o) (.inr j)

/-- Direct input-to-output readout. -/
def readInput : Matrix O I K := fun o j => readRow (F.output o) (.inl j)

/-- Unique solvability in determinant form. -/
def Regular : Prop := (1 - F.stateMatrix).det ≠ 0

/-- The input-output matrix at delay one. Its circuit semantics is used on
regular systems. -/
def matrix : Matrix O I K :=
  F.readInput + F.readState * (1 - F.stateMatrix)⁻¹ * F.inputMatrix

/-- Realizability by this particular regular feedback system. -/
def Realizes (M : Matrix O I K) : Prop := F.Regular ∧ F.matrix = M

end Feedback
end
end FeedbackModel


section Border
variable {K L I O : Type*} [Field K] [Field L] {s : ℕ}

/-- Matrices of regular feedback systems with at most the prescribed number of states. -/
def FeedbackAtMost (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ F : Feedback K I O s, F.Realizes M

end Border

end FGOWFUp.Linear

/-! ### The statements -/

namespace FGOWF.Statements

open FGOWFUp.Linear

universe u

/-- **Inverse closure.** If an invertible `h × h` matrix over a field is realized by a regular
feedback system with at most `S` states, then its inverse is realized by a regular feedback
system with at most `S + 2h` states.

Proved as `FGOWF.Proofs.feedback_inverse_closed`. -/
def FeedbackInverseClosed : Prop :=
  ∀ (K : Type u) [Field K] (h : ℕ) (A : Matrix (Fin h) (Fin h) K), A.det ≠ 0 →
    ∀ S : ℕ, FeedbackAtMost A S → FeedbackAtMost A⁻¹ (S + 2 * h)

/-- **Barrier.** If an invertible `h × h` matrix over a field is computed by an acyclic circuit
with at most `S` binary linear gates, then its inverse is realized by a regular feedback
system with at most `S + 2h` states.

Proved as `FGOWF.Proofs.acyclic_inverse_has_feedback`. -/
def AcyclicInverseHasFeedback : Prop :=
  ∀ (K : Type u) [Field K] (h : ℕ) (A : Matrix (Fin h) (Fin h) K), A.det ≠ 0 →
    ∀ S : ℕ, RealizableAtMost A S → FeedbackAtMost A⁻¹ (S + 2 * h)

end FGOWF.Statements
