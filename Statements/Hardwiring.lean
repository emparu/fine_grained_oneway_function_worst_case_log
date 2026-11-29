import Statements.Circuits

/-!
# Statement: hardwiring a program

The easy half of the claim that a universal map is as hard to invert as every map it can
simulate. Core Lean 4 only. Proved in `Proofs/Hardwiring.lean`.

Nothing here says that a universal map has a small circuit. For a universal circuit that is
Valiant's theorem, which is not formalized in this project.
-/

namespace FGOWF.Statements

/-- **Hardwiring.** Let `E` echo its program: `E (q ++ x) = q ++ U q x` for programs `q` of
`P` bits and data `x` of `n` bits, where `U q x` has `M ≥ 1` bits. Then a circuit that
inverts `E` on all of its outputs gives, for every fixed program `p`, a circuit that inverts
`x ↦ U p x` on all of its outputs, with exactly `2P + M` more gates.

Proved as `FGOWF.Proofs.hardwiring`. -/
def Hardwiring : Prop :=
  ∀ P n M : Nat, 0 < M →
    ∀ (U : List Bool → List Bool → List Bool) (E : List Bool → List Bool),
      (∀ q x, q.length = P → x.length = n → E (q ++ x) = q ++ U q x) →
      (∀ q x, q.length = P → x.length = n → (U q x).length = M) →
      ∀ p : List Bool, p.length = P →
        ∀ G : MCircuit, G.Inverts (P + M) (P + n) E →
          ∃ G' : MCircuit, G'.Inverts M n (fun x => U p x) ∧ G'.size = G.size + (2 * P + M)

end FGOWF.Statements
