import Proofs.FGOWF.Forward
import Proofs.FGOWF.Bridge
import Proofs.FGOWF.Universal

/-!
End-to-end statement: an explicit linear-size circuit for the planting map, and the
conditional lower bound for every circuit that inverts it on all of its outputs.

The stated form, with the hypothesis in bit-string form, is
`Statements.ConditionalGapSelector` (`Statements/Planting.lean`, proved in `Proofs/Planting.lean`).
-/

namespace FGOWF

theorem WF_plantGates (k m : Nat) (hm : 2 ≤ m) : WF (plantGates k m) (k + m + k * m) := by
  unfold plantGates
  simp only [WF_append, List.length_append, length_fetch, length_sel k m hm, length_zipAt,
    length_scanProg, List.length_cons, List.length_nil]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ⟨by show 0 < _; omega, by show 0 < _; omega, by show 0 < _; omega,
      by show 0 < _; omega, trivial⟩
  · exact WF_scanProg _ _ _ (by omega) (by omega)
  · exact ⟨by show 3 * m + 2 + k < _; omega, by show 1 < _; omega,
      by show 3 * m + 2 + 1 + k + 1 < _; omega, by show 2 < _; omega, trivial⟩
  · refine WF_fetch _ _ (fun p hp => ?_)
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · unfold selL at hp
        rw [List.mem_range'_1] at hp
        omega
      · unfold selU at hp
        obtain ⟨blk, hblk, hpb⟩ := List.mem_flatten.mp hp
        rw [List.mem_replicate] at hblk
        rw [hblk.2, List.mem_range'_1] at hpb
        omega
    · unfold selB at hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · rw [List.mem_replicate] at hp
          omega
        · rw [List.mem_replicate] at hp
          omega
      · obtain ⟨blk, hblk, hpb⟩ := List.mem_flatten.mp hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hblk
        rw [List.mem_range'_1] at hq
        rw [List.mem_replicate] at hpb
        omega
  · exact WF_zipAt _ _ _ _ _ (by omega) (by omega)
  · exact WF_zipAt _ _ _ _ _ (by omega) (by omega)
  · exact WF_zipAt _ _ _ _ _ (by omega) (by omega)

/-- The explicit circuit computes the planting map on every input. -/
theorem plantCircuit_computes (k m : Nat) (hm : 2 ≤ m) :
    (plantCircuit k m).Computes (k + m + k * m) (plant k m) := by
  refine ⟨⟨WF_plantGates k m hm, ?_⟩, ?_⟩
  · intro p hp
    show p < (plantGates k m).length + (k + m + k * m)
    have hp' : p ∈ List.range' 0 (k * m) := hp
    rw [List.mem_range'_1] at hp'
    omega
  · intro s hs
    have hu : (s.take k).length = k := by rw [List.length_take, hs]; omega
    have hb : ((s.drop k).take m).length = m := by
      rw [List.length_take, List.length_drop, hs]; omega
    have hL : (s.drop (k + m)).length = k * m := by rw [List.length_drop, hs]; omega
    have hsplit : s.take k ++ ((s.drop k).take m ++ s.drop (k + m)) = s := by
      have e : (s.drop k).drop m = s.drop (k + m) := by simp [List.drop_drop]
      rw [← e, List.take_append_drop, List.take_append_drop]
    have h := eval_plantCircuit_aux k m hm (s.take k) ((s.drop k).take m) (s.drop (k + m)) hu hb hL
    rw [hsplit] at h
    exact h

/-- **End-to-end theorem.** Let `w ≥ 1`, `m = 2^w`, `n = 2w·m` and `N = 2w + m + n`.

1. The planting map `{0,1}^N → {0,1}^n` has an explicit circuit with `6n + 3m + 4` gates.
2. If the upstream statement holds at `w` with bound `B` (every circuit deciding
   distinctness of `m` words of `2w` bits has at least `B` gates), then every circuit that
   inverts the planting map on all of its outputs has at least `B - (11n + 4m + 2w + 6)` gates. -/
theorem fine_grained_gap (w B : Nat) (hw : 1 ≤ w) (h : UpstreamForm w B) :
    (plantCircuit (2 * w) (2 ^ w)).Computes (2 * w + 2 ^ w + 2 * w * 2 ^ w)
        (plant (2 * w) (2 ^ w))
    ∧ (plantCircuit (2 * w) (2 ^ w)).size = 6 * (2 * w * 2 ^ w) + 3 * 2 ^ w + 4
    ∧ ∀ G : MCircuit,
        G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w)) →
        B ≤ G.size + (11 * (2 * w * 2 ^ w) + 4 * 2 ^ w + 2 * w + 6) := by
  have hm : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hF := plantCircuit_computes (2 * w) (2 ^ w) hm
  have hsz := size_plantCircuit (2 * w) (2 ^ w) hm
  refine ⟨hF, hsz, ?_⟩
  intro G hG
  have hlb := plant_inverter_lower_bound w B hw h (plantCircuit (2 * w) (2 ^ w)) G hF hG
  rw [hsz] at hlb
  omega

end FGOWF

open FGOWF in
#print axioms fine_grained_gap
open FGOWF in
#print axioms plant_inverter_lower_bound
open FGOWF in
#print axioms range_plant
open FGOWF in
#print axioms range_decider
open FGOWF in
#print axioms plantCircuit_computes

#check @FGOWF.fine_grained_gap
#check @FGOWF.range_plant
#check @FGOWF.range_decider
open FGOWF in
#print axioms inverter_exists_plant
