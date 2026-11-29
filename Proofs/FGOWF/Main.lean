import Proofs.FGOWF.Plant
import Statements.Planting

/-!
The conditional lower bound for inverting the planting map, in bit-string form.

The hypothesis `DistinctnessNeeds` is defined in `Statements/Planting.lean`.
-/

namespace FGOWF

def notGate : Gate := ⟨fun a _ => !a, 0, 0⟩

theorem output_append_not (gs : List Gate) (s : List Bool) :
    output (gs ++ [notGate]) s = !(output gs s) := by
  unfold output
  rw [run_append]
  show (!((run gs s).getD 0 false)) = _
  rw [getD_zero_eq_headD]

/-- The decider built from an inverter, as an explicit program: it decides distinctness of
`m` words of `k` bits and has `size G + size F + (k + m + k m) + 4 k m + 2` gates. -/
theorem decider_of_inverter (k m : Nat) (hk : 0 < k) (hm : 2 ≤ m)
    (F G : MCircuit)
    (hF : F.Computes (k + m + k * m) (plant k m))
    (hG : G.Inverts (k * m) (k + m + k * m) (plant k m)) :
    ∃ ds : List Gate, WF ds (k * m) ∧
      (∀ y, y.length = k * m → output ds y = decide ((chunks k m y).Nodup)) ∧
      ds.length = G.size + F.size + (k + m + k * m) + 4 * (k * m) + 2 := by
  have hn : 0 < k * m := Nat.mul_pos hk (by omega)
  obtain ⟨hwf, hlen, hcorr⟩ := range_decider (k * m) (k + m + k * m) (plant k m)
    (fun x hx => length_plant k m hm x hx) hn F G hF hG
  refine ⟨deciderGates (k * m) (k + m + k * m) F G ++ [notGate], ?_, ?_, ?_⟩
  · rw [WF_append]
    exact ⟨hwf, by show 0 < _; omega, by show 0 < _; omega, trivial⟩
  · intro y hy
    rw [output_append_not]
    have h1 := hcorr y hy
    have h2 := range_plant k m hm y hy
    by_cases hnd : (chunks k m y).Nodup
    · have : ¬ (output (deciderGates (k * m) (k + m + k * m) F G) y = true) := by
        intro ho
        exact (h2.mp (h1.mp ho)) hnd
      simp [hnd, this]
    · have : output (deciderGates (k * m) (k + m + k * m) F G) y = true :=
        h1.mpr (h2.mpr hnd)
      simp [hnd, this]
  · rw [List.length_append, hlen]
    rfl

/-- **Main theorem, bit-string form.** Let `k ≥ 1`, `m ≥ 2`. If every circuit deciding
distinctness of `m` words of `k` bits has at least `B` gates, then every circuit `G` that
inverts the planting map on all of its outputs satisfies
`B ≤ size G + size F + (k + m + k m) + 4 k m + 2`, where `F` is any circuit computing the
planting map. -/
theorem inverter_lower_bound (k m B : Nat) (hk : 0 < k) (hm : 2 ≤ m)
    (H : DistinctnessNeeds k m B)
    (F G : MCircuit)
    (hF : F.Computes (k + m + k * m) (plant k m))
    (hG : G.Inverts (k * m) (k + m + k * m) (plant k m)) :
    B ≤ G.size + F.size + (k + m + k * m) + 4 * (k * m) + 2 := by
  have hn : 0 < k * m := Nat.mul_pos hk (by omega)
  obtain ⟨hwf, hlen, hcorr⟩ := range_decider (k * m) (k + m + k * m) (plant k m)
    (fun x hx => length_plant k m hm x hx) hn F G hF hG
  have hB := H (deciderGates (k * m) (k + m + k * m) F G ++ [notGate])
    (by
      rw [WF_append]
      exact ⟨hwf, by show 0 < _; omega, by show 0 < _; omega, trivial⟩)
    (by
      intro y hy
      rw [output_append_not]
      have h1 := hcorr y hy
      have h2 := range_plant k m hm y hy
      by_cases hnd : (chunks k m y).Nodup
      · have : ¬ (output (deciderGates (k * m) (k + m + k * m) F G) y = true) := by
          intro ho
          exact (h2.mp (h1.mp ho)) hnd
        simp [hnd, this]
      · have : output (deciderGates (k * m) (k + m + k * m) F G) y = true :=
          h1.mpr (h2.mpr hnd)
        simp [hnd, this])
  rw [List.length_append, hlen] at hB
  simpa using hB

end FGOWF
