import Statements.Linear
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Inverting a matrix costs at most `2h` extra states in the feedback model

For the definitions of `Statements/Linear.lean` (copied from the comparator statement of
"The logarithmic exponent of finite Fourier transforms"):

* `acyclic_feedbackAtMost`: an acyclic circuit with `s` binary linear gates is a regular
  feedback system with `s` states realizing the same matrix;
* `inverse_feedbackAtMost`: if an invertible `h × h` matrix is realized by a regular feedback
  system with at most `S` states, its inverse is realized with at most `S + 2h` states;
* `inverse_of_acyclic`: so the inverse of a matrix with an `s`-gate acyclic circuit has a
  feedback system with at most `s + 2h` states.

That paper's lower bound holds for (border) feedback systems. Hence it bounds `A` and `A⁻¹`
alike, up to `2h`: it cannot certify that a linear map is cheap and its inverse expensive.

The stated forms are `FGOWF.Statements.FeedbackInverseClosed` and
`FGOWF.Statements.AcyclicInverseHasFeedback` (`Statements/Linear.lean`, proved in
`Proofs/Linear.lean`).
-/

open Matrix

namespace FGOWFUp.Linear

noncomputable section

variable {K : Type*} [Field K]

/-! ### Rows of the system as gate evaluations -/

theorem single_mul_sum {W : Type*} [Fintype W] [DecidableEq W] (a : W) (c : K) (v : W → K) :
    ∑ w, (Pi.single a c : W → K) w * v w = c * v a := by
  rw [Fintype.sum_eq_single a]
  · simp
  · intro w hw
    simp [Pi.single_eq_of_ne hw]

theorem gateRow_dot {W : Type*} [Fintype W] (g : BinaryGate K W) (v : W → K) :
    ∑ w, Feedback.gateRow g w * v w = g.eval v := by
  classical
  simp only [Feedback.gateRow, Pi.add_apply, add_mul, Finset.sum_add_distrib, single_mul_sum,
    BinaryGate.eval]

theorem readRow_dot {W : Type*} [Fintype W] (g : Readout K W) (v : W → K) :
    ∑ w, Feedback.readRow g w * v w = g.eval v := by
  classical
  cases g with
  | zero => simp [Feedback.readRow, Readout.eval]
  | scaled c w => simp only [Feedback.readRow, Readout.eval, single_mul_sum]

variable {I O : Type*} {s : ℕ}

theorem eq_row [Fintype I] (F : Feedback K I O s) (x : I → K) (z : Fin s → K) (i : Fin s) :
    (F.stateMatrix *ᵥ z + F.inputMatrix *ᵥ x) i = (F.equation i).eval (Sum.elim x z) := by
  rw [← gateRow_dot, Fintype.sum_sum_type]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Feedback.stateMatrix, Feedback.inputMatrix,
    Sum.elim_inl, Sum.elim_inr]
  ring

theorem out_row [Fintype I] (F : Feedback K I O s) (x : I → K) (z : Fin s → K) (o : O) :
    (F.readInput *ᵥ x + F.readState *ᵥ z) o = (F.output o).eval (Sum.elim x z) := by
  rw [← readRow_dot, Fintype.sum_sum_type]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Feedback.readState, Feedback.readInput,
    Sum.elim_inl, Sum.elim_inr]

/-! ### The unique state vector of a regular system -/

/-- The state vector of a system on input `x`. -/
def Feedback.sol [Fintype I] (F : Feedback K I O s) (x : I → K) : Fin s → K :=
  (1 - F.stateMatrix)⁻¹ *ᵥ (F.inputMatrix *ᵥ x)

theorem Feedback.sol_spec [Fintype I] (F : Feedback K I O s) (hF : F.Regular) (x : I → K) :
    F.sol x = F.stateMatrix *ᵥ F.sol x + F.inputMatrix *ᵥ x := by
  have hu : IsUnit (1 - F.stateMatrix).det := isUnit_iff_ne_zero.mpr hF
  have h1 : (1 - F.stateMatrix) *ᵥ F.sol x = F.inputMatrix *ᵥ x := by
    unfold Feedback.sol
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  rw [← h1]
  abel

theorem Feedback.sol_unique [Fintype I] (F : Feedback K I O s) (hF : F.Regular) (x : I → K)
    (z : Fin s → K) (hz : z = F.stateMatrix *ᵥ z + F.inputMatrix *ᵥ x) : z = F.sol x := by
  have hu : IsUnit (1 - F.stateMatrix).det := isUnit_iff_ne_zero.mpr hF
  have h1 : (1 - F.stateMatrix) *ᵥ z = F.inputMatrix *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm]
    exact hz
  calc z = ((1 - F.stateMatrix)⁻¹ * (1 - F.stateMatrix)) *ᵥ z := by
        rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    _ = F.sol x := by
        rw [← Matrix.mulVec_mulVec, h1]
        rfl

theorem Feedback.matrix_mulVec [Fintype I] (F : Feedback K I O s) (x : I → K) :
    F.matrix *ᵥ x = F.readInput *ᵥ x + F.readState *ᵥ F.sol x := by
  unfold Feedback.matrix Feedback.sol
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- A regular system's value on `x` is its readout at its own state vector. -/
theorem Feedback.matrix_mulVec_apply [Fintype I] (F : Feedback K I O s) (x : I → K) (o : O) :
    (F.matrix *ᵥ x) o = (F.output o).eval (Sum.elim x (F.sol x)) := by
  rw [Feedback.matrix_mulVec, out_row]

theorem matrix_eq_of_mulVec {m n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix m n K)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using this

/-! ### Acyclic circuits are feedback systems -/

/-- Rename the register wires of a gate after one more register is pushed on top. -/
def shiftWire {r : ℕ} : I ⊕ Fin r → I ⊕ Fin (r + 1)
  | .inl i => .inl i
  | .inr j => .inr j.succ

def shiftGate {r : ℕ} (g : BinaryGate K (I ⊕ Fin r)) : BinaryGate K (I ⊕ Fin (r + 1)) :=
  ⟨shiftWire g.left, shiftWire g.right, g.leftCoeff, g.rightCoeff⟩

theorem shiftGate_eval {r : ℕ} (g : BinaryGate K (I ⊕ Fin r)) (x : I → K) (v : Fin (r + 1) → K) :
    (shiftGate g).eval (Sum.elim x v) = g.eval (Sum.elim x (fun j => v j.succ)) := by
  have hw : ∀ w : I ⊕ Fin r, Sum.elim x v (shiftWire w) = Sum.elim x (fun j => v j.succ) w := by
    intro w; cases w <;> rfl
  simp only [shiftGate, BinaryGate.eval, hw]

/-- The equations of a program, in its own register numbering (newest register `0`). -/
def Program.eqs : {r : ℕ} → Program K I r → Fin r → BinaryGate K (I ⊕ Fin r)
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (shiftGate g) (fun j => shiftGate (p.eqs j))

theorem Program.value_spec : {r : ℕ} → (p : Program K I r) → (x : I → K) → (j : Fin r) →
    p.value x j = (p.eqs j).eval (Sum.elim x (p.value x))
  | _, .nil, _, j => j.elim0
  | _, .step p g, x, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Program.value, Program.eqs, Fin.cases_zero, shiftGate_eval, Fin.cases_succ]
    · simp only [Program.value, Program.eqs, Fin.cases_succ, shiftGate_eval]
      exact Program.value_spec p x j

theorem Program.homogeneous : {r : ℕ} → (p : Program K I r) → (v : Fin r → K) →
    (∀ j, v j = (p.eqs j).eval (Sum.elim 0 v)) → v = 0
  | _, .nil, v, _ => funext fun j => j.elim0
  | _, .step p g, v, hv => by
    have hs : (fun j => v (Fin.succ j)) = 0 := by
      apply Program.homogeneous p
      intro j
      have := hv j.succ
      simp only [Program.eqs, Fin.cases_succ, shiftGate_eval] at this
      exact this
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · have := hv 0
      simp only [Program.eqs, Fin.cases_zero, shiftGate_eval, hs] at this
      rw [this]
      simp [BinaryGate.eval]
    · exact congrFun hs j

/-- An acyclic circuit read as a feedback system. -/
def Circuit.toFeedback (c : Circuit K I O s) : Feedback K I O s :=
  ⟨c.program.eqs, c.output⟩

theorem Circuit.toFeedback_regular [Fintype I] (c : Circuit K I O s) : c.toFeedback.Regular := by
  unfold Feedback.Regular
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  apply Program.homogeneous c.program v
  intro j
  have := congrFun hv j
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  rw [this]
  have h2 := eq_row c.toFeedback 0 v j
  rw [Matrix.mulVec_zero, add_zero] at h2
  exact h2

theorem Circuit.toFeedback_realizes [Fintype I] (c : Circuit K I O s) :
    c.toFeedback.Realizes c.matrix := by
  classical
  refine ⟨c.toFeedback_regular, ?_⟩
  have hsol : ∀ x, c.toFeedback.sol x = c.program.value x := by
    intro x
    symm
    apply Feedback.sol_unique _ c.toFeedback_regular
    funext j
    rw [eq_row]
    exact Program.value_spec c.program x j
  ext o i
  have := Feedback.matrix_mulVec_apply c.toFeedback (Pi.single i 1) o
  rw [Matrix.mulVec_single_one, Matrix.col_apply, hsol] at this
  rw [this]
  unfold Circuit.matrix Circuit.eval
  rfl

theorem acyclic_feedbackAtMost [Fintype I] (M : Matrix O I K) (S : ℕ)
    (h : RealizableAtMost M S) : FeedbackAtMost M S := by
  obtain ⟨s, hs, c, hc⟩ := h
  exact ⟨s, hs, c.toFeedback, hc ▸ c.toFeedback_realizes⟩

/-! ### The inverse system -/

section Inverse

variable {h : ℕ}

/-- The three blocks of states: the unknowns `X`, the old states, the residuals `E`. -/
def X (h s : ℕ) (l : Fin h) : Fin (h + s + h) := Fin.castAdd h (Fin.castAdd s l)
def Old (h s : ℕ) (k : Fin s) : Fin (h + s + h) := Fin.castAdd h (Fin.natAdd h k)
def E (h s : ℕ) (l : Fin h) : Fin (h + s + h) := Fin.natAdd (h + s) l

theorem cases3 {P : Fin (h + s + h) → Prop} (hX : ∀ l, P (X h s l)) (hO : ∀ k, P (Old h s k))
    (hE : ∀ l, P (E h s l)) (i : Fin (h + s + h)) : P i := by
  refine Fin.addCases (motive := P) (fun i₁ => ?_) (fun l => hE l) i
  exact Fin.addCases (motive := fun j => P (Fin.castAdd h j)) (fun l => hX l) (fun k => hO k) i₁

def mapWire (h s : ℕ) : Fin h ⊕ Fin s → Fin (h + s + h)
  | .inl j => X h s j
  | .inr k => Old h s k

/-- Equation of a residual state: the old readout minus the new input. -/
def resEq (h s : ℕ) (l : Fin h) : Readout K (Fin h ⊕ Fin s) → BinaryGate K (Fin h ⊕ Fin (h + s + h))
  | .zero => ⟨.inr (X h s l), .inl l, 0, -1⟩
  | .scaled c w => ⟨.inr (mapWire h s w), .inl l, c, -1⟩

def invEq (F : Feedback K (Fin h) (Fin h) s) : Fin (h + s + h) → BinaryGate K (Fin h ⊕ Fin (h + s + h)) :=
  Fin.append
    (Fin.append
      (fun l => ⟨.inr (X h s l), .inr (E h s l), 1, 1⟩)
      (fun k => ⟨.inr (mapWire h s (F.equation k).left), .inr (mapWire h s (F.equation k).right),
        (F.equation k).leftCoeff, (F.equation k).rightCoeff⟩))
    (fun l => resEq h s l (F.output l))

/-- The system for the inverse: `x_l = x_l + e_l`, the old equations on `x`, and
`e_l = (old readout l) − y_l`; it reads out `x`. -/
def inv (F : Feedback K (Fin h) (Fin h) s) : Feedback K (Fin h) (Fin h) (h + s + h) where
  equation := invEq F
  output := fun l => .scaled 1 (.inr (X h s l))

omit [Field K] in
theorem elim_mapWire (y : Fin h → K) (Z : Fin (h + s + h) → K) (w : Fin h ⊕ Fin s) :
    Sum.elim y Z (.inr (mapWire h s w)) = Sum.elim (fun l => Z (X h s l)) (fun k => Z (Old h s k)) w := by
  cases w <;> rfl

theorem eval_X (F : Feedback K (Fin h) (Fin h) s) (y : Fin h → K) (Z : Fin (h + s + h) → K) (l : Fin h) :
    ((inv F).equation (X h s l)).eval (Sum.elim y Z) = Z (X h s l) + Z (E h s l) := by
  simp [inv, invEq, X, Fin.append_left, BinaryGate.eval]

theorem eval_Old (F : Feedback K (Fin h) (Fin h) s) (y : Fin h → K) (Z : Fin (h + s + h) → K)
    (k : Fin s) : ((inv F).equation (Old h s k)).eval (Sum.elim y Z) =
      (F.equation k).eval (Sum.elim (fun l => Z (X h s l)) (fun k => Z (Old h s k))) := by
  have : (inv F).equation (Old h s k) =
      ⟨.inr (mapWire h s (F.equation k).left), .inr (mapWire h s (F.equation k).right),
        (F.equation k).leftCoeff, (F.equation k).rightCoeff⟩ := by
    simp [inv, invEq, Old, Fin.append_left, Fin.append_right]
  rw [this]
  simp only [BinaryGate.eval, elim_mapWire]

theorem eval_E (F : Feedback K (Fin h) (Fin h) s) (y : Fin h → K) (Z : Fin (h + s + h) → K) (l : Fin h) :
    ((inv F).equation (E h s l)).eval (Sum.elim y Z) =
      (F.output l).eval (Sum.elim (fun l => Z (X h s l)) (fun k => Z (Old h s k))) - y l := by
  have : (inv F).equation (E h s l) = resEq h s l (F.output l) := by
    simp [inv, invEq, E, Fin.append_right]
  rw [this]
  cases F.output l with
  | zero => simp [resEq, BinaryGate.eval, Readout.eval]
  | scaled c w =>
    simp only [resEq, BinaryGate.eval, Readout.eval, elim_mapWire, Sum.elim_inl]
    ring

theorem inv_realizes (F : Feedback K (Fin h) (Fin h) s) (A : Matrix (Fin h) (Fin h) K)
    (hF : F.Realizes A) (hA : A.det ≠ 0) : (inv F).Realizes A⁻¹ := by
  obtain ⟨hreg, hmat⟩ := hF
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hout : ∀ (x : Fin h → K) l, (F.output l).eval (Sum.elim x (F.sol x)) = (A *ᵥ x) l := by
    intro x l
    rw [← Feedback.matrix_mulVec_apply, hmat]
  -- regularity: the homogeneous system has only the zero solution
  have hreg' : (inv F).Regular := by
    unfold Feedback.Regular
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hv0
    have hfix : ∀ i, v i = ((inv F).equation i).eval (Sum.elim 0 v) := by
      intro i
      have := congrFun hv i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      rw [this]
      have h2 := eq_row (inv F) 0 v i
      rw [Matrix.mulVec_zero, add_zero] at h2
      exact h2
    have hE0 : ∀ l, v (E h s l) = 0 := by
      intro l
      have := hfix (X h s l)
      rw [eval_X] at this
      have h2 : v (X h s l) + v (E h s l) - v (X h s l) = v (X h s l) - v (X h s l) := by
        rw [← this]
      rwa [add_sub_cancel_left, sub_self] at h2
    have hOld : (fun k => v (Old h s k)) = F.sol (fun l => v (X h s l)) := by
      apply Feedback.sol_unique F hreg
      funext k
      rw [eq_row F]
      have := hfix (Old h s k)
      rw [eval_Old] at this
      exact this
    have hAx : A *ᵥ (fun l => v (X h s l)) = 0 := by
      funext l
      have := hfix (E h s l)
      rw [eval_E, hOld, hout, hE0] at this
      simpa using this.symm
    have hX0 : (fun l => v (X h s l)) = 0 := by
      have := congrArg (fun u => A⁻¹ *ᵥ u) hAx
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAu] using this
    have hO0 : (fun k => v (Old h s k)) = 0 := by
      rw [hOld, hX0]
      simp [Feedback.sol]
    funext i
    exact cases3 (P := fun i => v i = 0) (fun l => congrFun hX0 l) (fun k => congrFun hO0 k) hE0 i
  refine ⟨hreg', ?_⟩
  apply matrix_eq_of_mulVec
  intro y
  -- the explicit solution: x = A⁻¹ y, the old states on x, zero residuals
  let x : Fin h → K := A⁻¹ *ᵥ y
  let Z : Fin (h + s + h) → K := Fin.append (Fin.append x (F.sol x)) (fun _ => 0)
  have hZX : ∀ l, Z (X h s l) = x l := by intro l; simp [Z, X, Fin.append_left]
  have hZO : ∀ k, Z (Old h s k) = F.sol x k := by intro k; simp [Z, Old, Fin.append_left, Fin.append_right]
  have hZE : ∀ l, Z (E h s l) = 0 := by intro l; simp [Z, E, Fin.append_right]
  have hXfun : (fun l => Z (X h s l)) = x := funext hZX
  have hOfun : (fun k => Z (Old h s k)) = F.sol x := funext hZO
  have hZsol : Z = (inv F).sol y := by
    apply Feedback.sol_unique _ hreg'
    funext i
    rw [eq_row]
    refine cases3 (P := fun i => Z i = ((inv F).equation i).eval (Sum.elim y Z)) ?_ ?_ ?_ i
    · intro l
      rw [eval_X, hZE, add_zero]
    · intro k
      rw [eval_Old, hXfun, hOfun, hZO, ← eq_row F x (F.sol x) k, ← Feedback.sol_spec F hreg x]
    · intro l
      rw [eval_E, hXfun, hOfun, hout, hZE]
      simp [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAu]
  funext l
  rw [Feedback.matrix_mulVec_apply, ← hZsol]
  simp [inv, Readout.eval, hZX, x]

/-- **Inverse closure.** If an invertible `h × h` matrix is realized by a regular feedback
system with at most `S` states, its inverse is realized with at most `S + 2h` states. -/
theorem inverse_feedbackAtMost (A : Matrix (Fin h) (Fin h) K) (hA : A.det ≠ 0) (S : ℕ)
    (hS : FeedbackAtMost A S) : FeedbackAtMost A⁻¹ (S + 2 * h) := by
  obtain ⟨s, hs, F, hF⟩ := hS
  exact ⟨h + s + h, by omega, inv F, inv_realizes F A hF hA⟩

/-- **Barrier.** The inverse of a matrix computed by an acyclic circuit with `S` binary linear
gates has a regular feedback system with at most `S + 2h` states. -/
theorem inverse_of_acyclic (A : Matrix (Fin h) (Fin h) K) (hA : A.det ≠ 0) (S : ℕ)
    (hS : RealizableAtMost A S) : FeedbackAtMost A⁻¹ (S + 2 * h) :=
  inverse_feedbackAtMost A hA S (acyclic_feedbackAtMost A S hS)

end Inverse

end

end FGOWFUp.Linear

#print axioms FGOWFUp.Linear.inverse_of_acyclic
