import Proofs.FGOWF.AddressForward

/-!
End-to-end statement for the address form of the planting map: an explicit linear-size
circuit, and the conditional lower bound for every circuit that inverts the map on all of
its outputs. The companion project `fgowf-upstream` discharges the hypothesis.

The stated forms are `Statements.ConditionalGapAddress` and `Statements.InverterExistsAddress`
(`Statements/Planting.lean`, proved in `Proofs/Planting.lean`).
-/

namespace FGOWF

/-- Lower bound for inverters of the address form, from the upstream statement. -/
theorem plantAddr_inverter_lower_bound (w B : Nat) (hw : 1 ≤ w) (h : UpstreamForm w B)
    (F G : MCircuit)
    (hF : F.Computes (4 * w + 2 * w * 2 ^ w) (plantAddr w))
    (hG : G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w)) :
    B ≤ G.size + F.size + (4 * w + 2 * w * 2 ^ w) + 4 * (2 * w * 2 ^ w) + 2 :=
  inverter_lower_bound_range (2 * w) (2 ^ w) (4 * w + 2 * w * 2 ^ w) B (by omega)
    (two_le_pow w hw) (distinctnessNeeds_of_upstream w B h) (plantAddr w)
    (fun x hx => length_plantAddr w hw x hx) (fun y hy => range_plantAddr w hw y hy) F G hF hG

/-- **End-to-end theorem, address form.** Let `w ≥ 1`, `m = 2^w`, `n = 2w·m` and `N = 4w + n`.

1. The address form `{0,1}^N → {0,1}^n` has an explicit circuit with `8n + 7m + 2w + 4` gates.
2. If the upstream statement holds at `w` with bound `B`, then every circuit that inverts the
   address form on all of its outputs has at least `B - (13n + 7m + 6w + 6)` gates. -/
theorem fine_grained_gap_addr (w B : Nat) (hw : 1 ≤ w) (h : UpstreamForm w B) :
    (plantAddrCircuit w).Computes (4 * w + 2 * w * 2 ^ w) (plantAddr w)
    ∧ (plantAddrCircuit w).size = 8 * (2 * w * 2 ^ w) + 7 * 2 ^ w + 2 * w + 4
    ∧ ∀ G : MCircuit,
        G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w) →
        B ≤ G.size + (13 * (2 * w * 2 ^ w) + 7 * 2 ^ w + 6 * w + 6) := by
  have hF := plantAddrCircuit_computes w hw
  have hsz := size_plantAddrCircuit w hw
  refine ⟨hF, hsz, ?_⟩
  intro G hG
  have hlb := plantAddr_inverter_lower_bound w B hw h (plantAddrCircuit w) G hF hG
  rw [hsz] at hlb
  omega

/-- **Non-vacuity.** The address form has an inverter, so the lower bound is not vacuous. -/
theorem inverter_exists_addr (w : Nat) (hw : 1 ≤ w) :
    ∃ G : MCircuit, G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w) := by
  classical
  have hpos : 0 < 2 * w * 2 ^ w := Nat.mul_pos (by omega) (Nat.two_pow_pos w)
  obtain ⟨n, hn⟩ : ∃ n, 2 * w * 2 ^ w = n + 1 := ⟨2 * w * 2 ^ w - 1, by omega⟩
  let g : List Bool → List Bool := fun y =>
    if h : ∃ x, x.length = 4 * w + 2 * w * 2 ^ w ∧ plantAddr w x = y then Classical.choose h
    else List.replicate (4 * w + 2 * w * 2 ^ w) false
  have hg : ∀ y, y.length = n + 1 → (g y).length = 4 * w + 2 * w * 2 ^ w := by
    intro y _
    simp only [g]
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · simp
  obtain ⟨C, hwf, hlen, heval⟩ := exists_circuit n (4 * w + 2 * w * 2 ^ w) g hg
  refine ⟨C, by rw [hn]; exact hwf, hlen, fun x hx => ?_⟩
  have hy : (plantAddr w x).length = n + 1 := by rw [length_plantAddr w hw x hx, hn]
  rw [heval _ hy]
  have h : ∃ x', x'.length = 4 * w + 2 * w * 2 ^ w ∧ plantAddr w x' = plantAddr w x :=
    ⟨x, hx, rfl⟩
  simp only [g]
  split
  · rename_i h'
    exact (Classical.choose_spec h').2
  · exact absurd h ‹_›

end FGOWF

open FGOWF in
#print axioms fine_grained_gap_addr
open FGOWF in
#print axioms range_plantAddr
open FGOWF in
#print axioms plantAddrCircuit_computes
open FGOWF in
#print axioms inverter_exists_addr

#check @FGOWF.fine_grained_gap_addr
#check @FGOWF.range_plantAddr
