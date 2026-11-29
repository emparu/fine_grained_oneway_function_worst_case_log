import Statements.Circuits

/-!
Fine-grained one-wayness of collision planting: basic lemmas about straight-line programs.
Core Lean 4 only (no Mathlib).

The model (`Gate`, `run`, `WF`, `output`, `MCircuit`) is defined in `Statements/Circuits.lean`.
-/

namespace FGOWF

/-! ### List helpers -/

theorem getD_app_left (a b : List Bool) (i : Nat) (h : i < a.length) :
    (a ++ b).getD i false = a.getD i false := by
  induction a generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h' : i < xs.length := by simpa using h
      simpa using ih i h'

theorem getD_app_right (a b : List Bool) (i : Nat) :
    (a ++ b).getD (a.length + i) false = b.getD i false := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have e : (x :: xs).length + i = (xs.length + i) + 1 := by simp; omega
    rw [e]
    simpa using ih

/-! ### Basic facts about `run` and `WF` -/

theorem run_append (gs₁ gs₂ : List Gate) (s : List Bool) :
    run (gs₁ ++ gs₂) s = run gs₂ (run gs₁ s) := by
  induction gs₁ generalizing s with
  | nil => rfl
  | cons g gs ih => simp [run, ih]

/-- Running a program only pushes new values on top of the stack. -/
theorem run_split (gs : List Gate) (s : List Bool) :
    ∃ t, t.length = gs.length ∧ run gs s = t ++ s := by
  induction gs generalizing s with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨t, ht, h⟩ := ih (g.op (s.getD g.i false) (s.getD g.j false) :: s)
    refine ⟨t ++ [g.op (s.getD g.i false) (s.getD g.j false)], by simp [ht], ?_⟩
    show run gs (g.op (s.getD g.i false) (s.getD g.j false) :: s) = _
    rw [h]
    simp

theorem length_run (gs : List Gate) (s : List Bool) :
    (run gs s).length = gs.length + s.length := by
  obtain ⟨t, ht, h⟩ := run_split gs s
  simp [h, ht]

/-- Frame property: a well-formed program for a stack `s` behaves the same on
any deeper stack `s ++ r`. -/
theorem run_frame (gs : List Gate) (s r : List Bool) (h : WF gs s.length) :
    run gs (s ++ r) = run gs s ++ r := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hi, hj, hw⟩ := h
    simp only [run]
    rw [getD_app_left s r g.i hi, getD_app_left s r g.j hj]
    exact ih (g.op (s.getD g.i false) (s.getD g.j false) :: s) (by simpa using hw)

theorem WF_append (gs₁ gs₂ : List Gate) (k : Nat) :
    WF (gs₁ ++ gs₂) k ↔ WF gs₁ k ∧ WF gs₂ (k + gs₁.length) := by
  induction gs₁ generalizing k with
  | nil => simp [WF]
  | cons g gs ih =>
    simp only [List.cons_append, WF, ih, List.length_cons]
    have e : k + 1 + gs.length = k + (gs.length + 1) := by omega
    rw [e]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, c⟩, d⟩
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, c, d⟩

theorem WF_mono (gs : List Gate) (k k' : Nat) (h : WF gs k) (hk : k ≤ k') : WF gs k' := by
  induction gs generalizing k k' with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨hi, hj, hw⟩ := h
    exact ⟨by omega, by omega, ih (k + 1) (k' + 1) hw (by omega)⟩

end FGOWF
