import Proofs.FGOWF.Final
import ListDistinct

/-!
# The inversion lower bound for the planting map, discharged by the upstream Lean proofs

`FGOWF` (core Lean only) proves that an inverter for the planting map yields a decider for
element distinctness, and gives an explicit linear-size circuit for the map. Here the decider
is fed to `ListDistinctExposition.circuit_lower` (Rickard Robin, `ListDistinct.lean`), which is
derived from `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList` (openai/math, Theorem 2.2
of "The matrix multiplication exponent is nine fourths"). Both are imported unchanged.

The final statement `fine_grained_gap_unconditional` mentions only `FGOWF` definitions
(straight-line programs, the planting map, circuits and inverters) and Mathlib's reals.
Its stated form is `FGOWF.Statements.Tier5Selector` (`Statements/Tier5.lean`), which
`Proofs/Tier5.lean` derives from it.
-/

open Filter

namespace FGOWFUp

open OAI.LinearAlgebra.MatrixExponent (Wire Val word tree flatten listBits)
open ListDistinctExposition (toL wl app toW inputBits inputBits_pair)

/-! ### The two copies of straight-line programs agree -/

/-- `FGOWF.Gate` and `ListDistinctExposition.Gate` are the same structure; translate. -/
def toR (g : FGOWF.Gate) : ListDistinctExposition.Gate := ⟨g.op, g.i, g.j⟩

theorem run_toR (gs : List FGOWF.Gate) (s : List Bool) :
    ListDistinctExposition.run (gs.map toR) s = FGOWF.run gs s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, ListDistinctExposition.run, FGOWF.run, toR]
    exact ih _

theorem WF_toR (gs : List FGOWF.Gate) (k : ℕ) :
    ListDistinctExposition.WF (gs.map toR) k ↔ FGOWF.WF gs k := by
  induction gs generalizing k with
  | nil => exact Iff.rfl
  | cons g gs ih =>
    simp only [List.map_cons, ListDistinctExposition.WF, FGOWF.WF, toR, ih]

theorem output_toR (gs : List FGOWF.Gate) (s : List Bool) :
    ListDistinctExposition.output (gs.map toR) s = FGOWF.output gs s := by
  unfold ListDistinctExposition.output FGOWF.output
  rw [run_toR]

/-! ### The upstream input encoding, cut into words -/

theorem inputBits_word : (k : ℕ) → (x : Val (word k)) → inputBits (word k) x = toL k x
  | 0, _ => rfl
  | k + 1, x => by
    have h := inputBits_pair .bit (word k) x
    rw [inputBits_word k x.2] at h
    exact h

theorem length_toL : (k : ℕ) → (x : Val (word k)) → (toL k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [toL, length_toL k x.2]

theorem toL_injective : (k : ℕ) → (x y : Val (word k)) → toL k x = toL k y → x = y
  | 0, _, _, _ => rfl
  | k + 1, x, y, h => by
    simp only [toL, List.cons.injEq] at h
    exact Prod.ext h.1 (toL_injective k x.2 y.2 h.2)

theorem inputBits_tree (a : Wire) : (w : ℕ) → (x : Val (tree w a)) →
    inputBits (tree w a) x = ((flatten w x).map (inputBits a)).flatten
  | 0, x => by simp [flatten]
  | w + 1, x => by
    have h := inputBits_pair (tree w a) (tree w a) x
    rw [inputBits_tree a w x.1, inputBits_tree a w x.2] at h
    rw [h]
    simp [flatten]

theorem length_flatten {a : Wire} : (w : ℕ) → (x : Val (tree w a)) →
    (flatten w x).length = 2 ^ w
  | 0, _ => rfl
  | w + 1, x => by
    simp only [flatten, List.length_append, length_flatten w x.1, length_flatten w x.2]
    rw [Nat.pow_succ]; omega

theorem chunks_inputBits (k w : ℕ) (x : Val (tree w (word k))) :
    FGOWF.chunks k (2 ^ w) (inputBits (tree w (word k)) x) = (flatten w x).map (toL k) := by
  rw [inputBits_tree]
  have e : (flatten w x).map (inputBits (word k)) = (flatten w x).map (toL k) := by
    apply List.map_congr_left
    intro v _
    exact inputBits_word k v
  rw [e]
  have hl : ((flatten w x).map (toL k)).length = 2 ^ w := by
    rw [List.length_map, length_flatten]
  have := FGOWF.chunks_flatten k ((flatten w x).map (toL k)) (by
    intro v hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact length_toL k z)
  rw [hl] at this
  exact this

theorem length_inputBits_tree (k w : ℕ) (x : Val (tree w (word k))) :
    (inputBits (tree w (word k)) x).length = k * 2 ^ w := by
  induction w with
  | zero =>
    show (inputBits (word k) x).length = _
    rw [inputBits_word, length_toL]; simp
  | succ w ih =>
    have h := inputBits_pair (tree w (word k)) (tree w (word k)) x
    show (inputBits (.pair (tree w (word k)) (tree w (word k))) x).length = _
    rw [h, List.length_append, ih x.1, ih x.2, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

/-! ### The upstream bound, in the bit-string form of `FGOWF` -/

/-- Robin's `circuit_lower`, restated for `FGOWF` programs acting on bit strings. -/
theorem upstream_bitstring :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ gs : List FGOWF.Gate,
      FGOWF.WF gs (2 * w * 2 ^ w) →
      (∀ y : List Bool, y.length = 2 * w * 2 ^ w →
        FGOWF.output gs y = decide ((FGOWF.chunks (2 * w) (2 ^ w) y).Nodup)) →
      ((listBits w : ℕ) : ℝ) * ((w : ℝ) ^ σ - 3)
        < 3 * (2 * (listBits w : ℝ) + 4 * gs.length + 1) := by
  obtain ⟨σ, hσ, h⟩ := ListDistinctExposition.circuit_lower (ZMod 2)
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h] with w hw gs hwf hc
  have hwf' : ListDistinctExposition.WF (gs.map toR) (listBits w) := (WF_toR gs _).mpr hwf
  have hc' : ∀ x : Val (tree w (word (2 * w))),
      ListDistinctExposition.output (gs.map toR) (inputBits _ x) = decide (flatten w x).Nodup := by
    intro x
    rw [output_toR, hc _ (by rw [length_inputBits_tree]), chunks_inputBits]
    exact decide_eq_decide.mpr
      (FGOWF.nodup_map_of_injective (toL (2 * w)) (toL_injective (2 * w)) (flatten w x))
  have := hw (gs.map toR) hwf' hc'
  rwa [List.length_map] at this

/-! ### The end-to-end theorem -/

/-- **Theorem.** There is `σ > 0` such that for all large `w`, with `m = 2^w`, `n = 2w·m` and
`N = 2w + m + n`:

1. the explicit circuit `plantCircuit` computes the planting map `{0,1}^N → {0,1}^n`
   on every input, with `6n + 3m + 4` gates;
2. every circuit `G` (straight-line program over all binary gates, any outputs) that inverts
   the planting map on all of its outputs satisfies `n · (w^σ − 200) < 12 · size G`.

The proof uses `ListDistinctExposition.circuit_lower` and, through it,
`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList`. -/
theorem fine_grained_gap_unconditional :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop,
      (FGOWF.plantCircuit (2 * w) (2 ^ w)).Computes (2 * w + 2 ^ w + 2 * w * 2 ^ w)
          (FGOWF.plant (2 * w) (2 ^ w))
      ∧ (FGOWF.plantCircuit (2 * w) (2 ^ w)).size = 6 * (2 * w * 2 ^ w) + 3 * 2 ^ w + 4
      ∧ ∀ G : FGOWF.MCircuit,
          G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (FGOWF.plant (2 * w) (2 ^ w)) →
          ((2 * w * 2 ^ w : ℕ) : ℝ) * ((w : ℝ) ^ σ - 200) < 12 * (G.size : ℝ) := by
  obtain ⟨σ, hσ, h⟩ := upstream_bitstring
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with w hw hw1
  have hm : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw1
  have hF := FGOWF.plantCircuit_computes (2 * w) (2 ^ w) hm
  have hsz := FGOWF.size_plantCircuit (2 * w) (2 ^ w) hm
  refine ⟨hF, hsz, ?_⟩
  intro G hG
  obtain ⟨ds, hwf, hcorr, hlen⟩ :=
    FGOWF.decider_of_inverter (2 * w) (2 ^ w) (by omega) hm _ G hF hG
  have key := hw ds hwf hcorr
  rw [hsz] at hlen
  -- the sizes, as natural numbers
  have hA : 2 * 2 ^ w ≤ 2 * w * 2 ^ w := Nat.mul_le_mul_right _ (by omega)
  have hB : 4 * w ≤ 2 * w * 2 ^ w := by
    calc 4 * w = 2 * w * 2 := by ring
      _ ≤ 2 * w * 2 ^ w := Nat.mul_le_mul_left _ hm
  have hC : 4 ≤ 2 * w * 2 ^ w := le_trans (by omega) hB
  have hL : listBits w = 2 * w * 2 ^ w := rfl
  rw [hL] at key
  generalize 2 * w * 2 ^ w = n at key hlen hA hB hC ⊢
  generalize 2 ^ w = m at hlen hA
  have hNat : 12 * ds.length + 9 * n + 3 ≤ 12 * G.size + 200 * n := by omega
  have hR : (12 * ds.length + 9 * n + 3 : ℝ) ≤ 12 * G.size + 200 * n := by exact_mod_cast hNat
  rw [mul_sub] at key ⊢
  linarith

end FGOWFUp

#print axioms FGOWFUp.fine_grained_gap_unconditional
#check @FGOWFUp.fine_grained_gap_unconditional
