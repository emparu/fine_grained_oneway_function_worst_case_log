import Statements.Circuits
import Statements.Maps

/-!
# Statements about the planting maps that are proved in core Lean

Every definition below is a proposition; none is assumed anywhere. Each is proved in
`Proofs/Planting.lean` under the name given in its docstring. Nothing here depends on
Mathlib or on the upstream repositories.

The lower bounds in this file are conditional: they take a circuit lower bound for element
distinctness as the hypothesis `DistinctnessNeeds`. The unconditional theorems, in which
that hypothesis is discharged by the upstream proofs, are stated in `Statements/Tier5.lean`
of the project `fgowf-upstream`.
-/

namespace FGOWF

/-- Per-size circuit lower bound for element distinctness, bit-string form: every
straight-line program deciding whether `m` words of `k` bits are pairwise distinct has
at least `B` gates. This is a hypothesis of the theorems below, never an axiom. -/
def DistinctnessNeeds (k m B : Nat) : Prop :=
  ∀ gs : List Gate, WF gs (k * m) →
    (∀ y, y.length = k * m → output gs y = decide ((chunks k m y).Nodup)) → B ≤ gs.length

namespace Statements

/-- **Range of the selector form.** For `m ≥ 2`, a string of `k * m` bits is an output of
`plant k m` exactly when, cut into `m` words of `k` bits, it has a repeated word.

Proved as `FGOWF.Proofs.plant_range`. -/
def PlantRange : Prop :=
  ∀ k m : Nat, 2 ≤ m → ∀ y : List Bool, y.length = k * m →
    ((∃ s, s.length = k + m + k * m ∧ plant k m s = y) ↔ ¬ (chunks k m y).Nodup)

/-- **Range of the address form.** For `w ≥ 1`, a string of `2w·2^w` bits is an output of
`plantAddr w` exactly when, cut into `2^w` words of `2w` bits, it has a repeated word.

Proved as `FGOWF.Proofs.plant_addr_range`. -/
def PlantAddrRange : Prop :=
  ∀ w : Nat, 1 ≤ w → ∀ y : List Bool, y.length = 2 * w * 2 ^ w →
    ((∃ s, s.length = 4 * w + 2 * w * 2 ^ w ∧ plantAddr w s = y)
      ↔ ¬ (chunks (2 * w) (2 ^ w) y).Nodup)

/-- **The reduction.** Let `f` map `N` bits to `n ≥ 1` bits. From a circuit `F` computing `f`
and a circuit `G` inverting `f` on every image point, one gets a program with
`size G + size F + N + 4n + 1` gates that decides membership in the range of `f`.

Proved as `FGOWF.Proofs.inverter_gives_range_decider`. -/
def InverterGivesRangeDecider : Prop :=
  ∀ (n N : Nat) (f : List Bool → List Bool),
    (∀ x, x.length = N → (f x).length = n) → 0 < n →
    ∀ F G : MCircuit, F.Computes N f → G.Inverts n N f →
      ∃ ds : List Gate, WF ds n ∧ ds.length = G.size + F.size + N + 4 * n + 1 ∧
        ∀ y, y.length = n → (output ds y = true ↔ ∃ x, x.length = N ∧ f x = y)

/-- **Conditional gap, selector form.** Let `k ≥ 1`, `m ≥ 2`, `n = k * m`.

1. `plant k m` has a circuit with `6n + 3m + 4` gates.
2. If every program deciding distinctness of `m` words of `k` bits has at least `B` gates,
   then every circuit inverting `plant k m` on all of its outputs has at least
   `B - (11n + 4m + k + 6)` gates.

Proved as `FGOWF.Proofs.conditional_gap_selector`. -/
def ConditionalGapSelector : Prop :=
  ∀ k m B : Nat, 0 < k → 2 ≤ m → DistinctnessNeeds k m B →
    (∃ F : MCircuit, F.Computes (k + m + k * m) (plant k m) ∧ F.size = 6 * (k * m) + 3 * m + 4)
    ∧ ∀ G : MCircuit, G.Inverts (k * m) (k + m + k * m) (plant k m) →
        B ≤ G.size + (11 * (k * m) + 4 * m + k + 6)

/-- **Conditional gap, address form.** Let `w ≥ 1`, `m = 2^w`, `n = 2w·m`.

1. `plantAddr w` has a circuit with `8n + 7m + 2w + 4` gates.
2. If every program deciding distinctness of `m` words of `2w` bits has at least `B` gates,
   then every circuit inverting `plantAddr w` on all of its outputs has at least
   `B - (13n + 7m + 6w + 6)` gates.

Proved as `FGOWF.Proofs.conditional_gap_address`. -/
def ConditionalGapAddress : Prop :=
  ∀ w B : Nat, 1 ≤ w → DistinctnessNeeds (2 * w) (2 ^ w) B →
    (∃ F : MCircuit, F.Computes (4 * w + 2 * w * 2 ^ w) (plantAddr w)
        ∧ F.size = 8 * (2 * w * 2 ^ w) + 7 * 2 ^ w + 2 * w + 4)
    ∧ ∀ G : MCircuit, G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w) →
        B ≤ G.size + (13 * (2 * w * 2 ^ w) + 7 * 2 ^ w + 6 * w + 6)

/-- **Inverters exist, selector form.** The lower bounds are not vacuous: for `k ≥ 1`, `m ≥ 2`
some circuit inverts `plant k m` on all of its outputs. (The circuit given by the proof has
exponential size; the statement says nothing about how small an inverter can be.)

Proved as `FGOWF.Proofs.inverter_exists_selector`. -/
def InverterExistsSelector : Prop :=
  ∀ k m : Nat, 0 < k → 2 ≤ m →
    ∃ G : MCircuit, G.Inverts (k * m) (k + m + k * m) (plant k m)

/-- **Inverters exist, address form.**

Proved as `FGOWF.Proofs.inverter_exists_address`. -/
def InverterExistsAddress : Prop :=
  ∀ w : Nat, 1 ≤ w →
    ∃ G : MCircuit, G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w)

end Statements

end FGOWF
