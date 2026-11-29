import Statements.Planting
import Proofs.FGOWF.AddressFinal

/-!
# Proofs of the statements in `Statements/Planting.lean`

Each theorem below has as its type one of the propositions defined there, so the Lean kernel
checks that what is proved is exactly what is stated. The work is done in `Proofs/FGOWF/`;
this file only assembles it. The forward circuits whose existence is asserted are the
explicit `plantCircuit` (`Proofs/FGOWF/Forward.lean`) and `plantAddrCircuit`
(`Proofs/FGOWF/AddressForward.lean`).
-/

namespace FGOWF.Proofs

theorem plant_range : Statements.PlantRange :=
  fun k m hm y hy => FGOWF.range_plant k m hm y hy

theorem plant_addr_range : Statements.PlantAddrRange :=
  fun w hw y hy => FGOWF.range_plantAddr w hw y hy

theorem inverter_gives_range_decider : Statements.InverterGivesRangeDecider := by
  intro n N f hf hn F G hF hG
  obtain ⟨hwf, hlen, hcorr⟩ := FGOWF.range_decider n N f hf hn F G hF hG
  exact ⟨deciderGates n N F G, hwf, hlen, hcorr⟩

theorem conditional_gap_selector : Statements.ConditionalGapSelector := by
  intro k m B hk hm H
  have hF := plantCircuit_computes k m hm
  have hsz := size_plantCircuit k m hm
  refine ⟨⟨plantCircuit k m, hF, hsz⟩, ?_⟩
  intro G hG
  have hlb := inverter_lower_bound k m B hk hm H (plantCircuit k m) G hF hG
  rw [hsz] at hlb
  omega

theorem conditional_gap_address : Statements.ConditionalGapAddress := by
  intro w B hw H
  have hF := plantAddrCircuit_computes w hw
  have hsz := size_plantAddrCircuit w hw
  refine ⟨⟨plantAddrCircuit w, hF, hsz⟩, ?_⟩
  intro G hG
  have hlb := inverter_lower_bound_range (2 * w) (2 ^ w) (4 * w + 2 * w * 2 ^ w) B (by omega)
    (two_le_pow w hw) H (plantAddr w) (fun x hx => length_plantAddr w hw x hx)
    (fun y hy => range_plantAddr w hw y hy) (plantAddrCircuit w) G hF hG
  rw [hsz] at hlb
  omega

theorem inverter_exists_selector : Statements.InverterExistsSelector :=
  fun k m hk hm => FGOWF.inverter_exists k m hk hm

theorem inverter_exists_address : Statements.InverterExistsAddress :=
  fun w hw => FGOWF.inverter_exists_addr w hw

end FGOWF.Proofs

#print axioms FGOWF.Proofs.plant_range
#print axioms FGOWF.Proofs.plant_addr_range
#print axioms FGOWF.Proofs.inverter_gives_range_decider
#print axioms FGOWF.Proofs.conditional_gap_selector
#print axioms FGOWF.Proofs.conditional_gap_address
#print axioms FGOWF.Proofs.inverter_exists_selector
#print axioms FGOWF.Proofs.inverter_exists_address
