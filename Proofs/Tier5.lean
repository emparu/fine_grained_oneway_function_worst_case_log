import Statements.Tier5
import Proofs.FGOWFUp.AddressGap
import Proofs.FGOWF.AddressFinal

/-!
# Proofs of the main theorems stated in `Statements/Tier5.lean`

Each theorem below has as its type one of the propositions defined there, so the Lean kernel
checks that what is proved is exactly what is stated.

The work is in `Proofs/FGOWFUp.lean` (`fine_grained_gap_unconditional`) and
`Proofs/FGOWFUp/AddressGap.lean` (`fine_grained_gap_addr_unconditional`), which combine the
reduction of `Proofs/FGOWF/` with the upstream lower bound for list distinctness
(`ListDistinct.lean`, resting on `OAI/`). The forward circuits whose existence is asserted
are the explicit `FGOWF.plantCircuit` and `FGOWF.plantAddrCircuit`. The inverters whose
existence is asserted come from `Proofs/FGOWF/Universal.lean`.
-/

open Filter

namespace FGOWF.Proofs

theorem tier5_selector : Statements.Tier5Selector := by
  obtain ⟨σ, hσ, h⟩ := FGOWFUp.fine_grained_gap_unconditional
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with w hw hw1
  obtain ⟨hF, hsz, hlb⟩ := hw
  exact ⟨⟨_, hF, hsz⟩, FGOWF.inverter_exists_plant w hw1, hlb⟩

theorem tier5_address : Statements.Tier5Address := by
  obtain ⟨σ, hσ, h⟩ := FGOWFUp.fine_grained_gap_addr_unconditional
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with w hw hw1
  obtain ⟨hF, hsz, hlb⟩ := hw
  exact ⟨⟨_, hF, hsz⟩, FGOWF.inverter_exists_addr w hw1, hlb⟩

end FGOWF.Proofs

#print axioms FGOWF.Proofs.tier5_selector
#print axioms FGOWF.Proofs.tier5_address
