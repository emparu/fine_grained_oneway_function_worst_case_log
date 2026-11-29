import Proofs.FGOWFUp
import Proofs.FGOWF.AddressForward

/-!
# The inversion lower bound for the address form of the planting map

Same statement as `FGOWFUp.fine_grained_gap_unconditional`, for the map `FGOWF.plantAddr` that
writes one word into two addressed positions of a list. On uniformly random inputs its output
is a random list with one planted repeated word, so the trivial average-case attack on the
selector form does not apply. The proof is the same reduction: `FGOWF.decider_of_inverter_addr`
turns an inverter into a program for list distinctness, which `upstream_bitstring` bounds.
The stated form is `FGOWF.Statements.Tier5Address` (`Statements/Tier5.lean`), which
`Proofs/Tier5.lean` derives from the theorem below.
-/

open Filter

namespace FGOWFUp

open OAI.LinearAlgebra.MatrixExponent (listBits)

/-- **Theorem (address form).** There is `σ > 0` such that for all large `w`, with `m = 2^w`,
`n = 2w·m` and `N = 4w + n`:

1. the explicit circuit `plantAddrCircuit w` computes the address form `{0,1}^N → {0,1}^n` on
   every input, with `8n + 7m + 2w + 4` gates;
2. every circuit `G` that inverts the address form on all of its outputs satisfies
   `n · (w^σ − 250) < 12 · size G`. -/
theorem fine_grained_gap_addr_unconditional :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop,
      (FGOWF.plantAddrCircuit w).Computes (4 * w + 2 * w * 2 ^ w) (FGOWF.plantAddr w)
      ∧ (FGOWF.plantAddrCircuit w).size = 8 * (2 * w * 2 ^ w) + 7 * 2 ^ w + 2 * w + 4
      ∧ ∀ G : FGOWF.MCircuit,
          G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (FGOWF.plantAddr w) →
          ((2 * w * 2 ^ w : ℕ) : ℝ) * ((w : ℝ) ^ σ - 250) < 12 * (G.size : ℝ) := by
  obtain ⟨σ, hσ, h⟩ := upstream_bitstring
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with w hw hw1
  have hm : 2 ≤ 2 ^ w := FGOWF.two_le_pow w hw1
  have hF := FGOWF.plantAddrCircuit_computes w hw1
  have hsz := FGOWF.size_plantAddrCircuit w hw1
  refine ⟨hF, hsz, ?_⟩
  intro G hG
  obtain ⟨ds, hwf, hcorr, hlen⟩ := FGOWF.decider_of_inverter_addr w hw1 _ G hF hG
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
  have hNat : 12 * ds.length + 9 * n + 3 ≤ 12 * G.size + 250 * n := by omega
  have hR : (12 * ds.length + 9 * n + 3 : ℝ) ≤ 12 * G.size + 250 * n := by exact_mod_cast hNat
  rw [mul_sub] at key ⊢
  linarith

end FGOWFUp

#print axioms FGOWFUp.fine_grained_gap_addr_unconditional
#check @FGOWFUp.fine_grained_gap_addr_unconditional
