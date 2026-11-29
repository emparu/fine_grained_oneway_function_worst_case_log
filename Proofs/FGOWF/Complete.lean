import Proofs.FGOWF.AddressForward

/-!
Hardwiring a program: the easy half of the statement that a universal map is as hard to
invert as every map it can simulate.

Let `E (q ++ x) = q ++ U q x` for programs `q` of length `P` and data `x` of length `n`,
where `U q x` has `M ≥ 1` bits. A circuit that inverts `E` on all of its outputs yields,
for every fixed program `p`, a circuit that inverts `x ↦ U p x` on all of its outputs with
`2P + M` more gates: `P` constants and `P + M` copies.

Nothing here says that `E` has a small circuit. For a universal circuit `U` that is
Valiant's theorem, which is not formalized.

The stated form is `Statements.Hardwiring` (`Statements/Hardwiring.lean`, proved in
`Proofs/Hardwiring.lean`).
-/

namespace FGOWF

/-- Gates that push the given bits, first bit first. -/
def constGates : List Bool → List Gate
  | [] => []
  | b :: bs => ⟨fun _ _ => b, 0, 0⟩ :: constGates bs

theorem length_constGates (p : List Bool) : (constGates p).length = p.length := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [constGates, ih]

theorem run_constGates (p s : List Bool) : run (constGates p) s = p.reverse ++ s := by
  induction p generalizing s with
  | nil => rfl
  | cons b bs ih => simp [constGates, run, ih]

theorem WF_constGates (p : List Bool) (k : Nat) (hk : 0 < k) : WF (constGates p) k := by
  induction p generalizing k with
  | nil => trivial
  | cons b bs ih => exact ⟨hk, hk, ih (k + 1) (by omega)⟩

/-- A circuit for `s ↦ p ++ s` on inputs of length `M`, with `p.length` gates. -/
def constPre (p : List Bool) (M : Nat) : MCircuit :=
  ⟨constGates p.reverse, List.range' 0 (p.length + M)⟩

theorem constPre_computes (p : List Bool) (M : Nat) (hM : 0 < M) :
    (constPre p M).Computes M (fun s => p ++ s) := by
  refine ⟨⟨WF_constGates _ _ hM, ?_⟩, ?_⟩
  · intro q hq
    show q < (constGates p.reverse).length + M
    have hq' : q ∈ List.range' 0 (p.length + M) := hq
    rw [List.mem_range'_1] at hq'
    rw [length_constGates, List.length_reverse]
    omega
  · intro s hs
    show List.map (fun q => (run (constGates p.reverse) s).getD q false)
        (List.range' 0 (p.length + M)) = p ++ s
    rw [run_constGates, List.reverse_reverse]
    have h := map_getD_range' [] (p ++ s)
    simp only [List.length_nil, List.nil_append, List.length_append, hs] at h
    exact h

/-- **Hardwiring.** If `E` echoes its program, `E (q ++ x) = q ++ U q x`, then an inverter
for `E` gives an inverter for `x ↦ U p x`, for every program `p`, with `2P + M` more gates. -/
theorem inverter_of_program (P n M : Nat) (hM : 0 < M)
    (U : List Bool → List Bool → List Bool) (E : List Bool → List Bool)
    (hE : ∀ q x, q.length = P → x.length = n → E (q ++ x) = q ++ U q x)
    (hU : ∀ q x, q.length = P → x.length = n → (U q x).length = M)
    (p : List Bool) (hp : p.length = P)
    (G : MCircuit) (hG : G.Inverts (P + M) (P + n) E) :
    ∃ G' : MCircuit, G'.Inverts M n (fun x => U p x) ∧ G'.size = G.size + (2 * P + M) := by
  obtain ⟨hwfG, hlenG, hinv⟩ := hG
  have hGc : G.Computes (P + M) (fun s => G.eval s) := ⟨hwfG, fun s _ => rfl⟩
  have hC := compC_computes M (P + M) (fun s => p ++ s) (fun s => G.eval s) (constPre p M) G
    (constPre_computes p M hM) (by intro s hs; simp [hp, hs]) hGc
  obtain ⟨⟨hwf, houts⟩, hc⟩ := hC
  refine ⟨⟨(compC (constPre p M) G).gates, G.outs.drop P⟩, ⟨⟨hwf, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact houts q (List.mem_of_mem_drop hq)
  · show (G.outs.drop P).length = n
    rw [List.length_drop, hlenG]
    omega
  · intro x hx
    have hy : (U p x).length = M := hU p x hp hx
    have hev : (⟨(compC (constPre p M) G).gates, G.outs.drop P⟩ : MCircuit).eval (U p x)
        = (G.eval (p ++ U p x)).drop P := by
      have h1 : (compC (constPre p M) G).eval (U p x) = G.eval (p ++ U p x) := hc (U p x) hy
      rw [← h1]
      show List.map _ (G.outs.drop P) = List.drop P (List.map _ G.outs)
      rw [List.map_drop]
    show U p ((⟨(compC (constPre p M) G).gates, G.outs.drop P⟩ : MCircuit).eval (U p x)) = U p x
    rw [hev]
    have hzlen : (G.eval (p ++ U p x)).length = P + n := by
      rw [MCircuit.length_eval, hlenG]
    have himg : E (G.eval (p ++ U p x)) = p ++ U p x := by
      have h1 := hinv (p ++ x) (by simp [hp, hx])
      rw [hE p x hp hx] at h1
      exact h1
    have htl : ((G.eval (p ++ U p x)).take P).length = P := by
      rw [List.length_take, hzlen]; omega
    have hdl : ((G.eval (p ++ U p x)).drop P).length = n := by
      rw [List.length_drop, hzlen]; omega
    have h2 : E (G.eval (p ++ U p x))
        = (G.eval (p ++ U p x)).take P
          ++ U ((G.eval (p ++ U p x)).take P) ((G.eval (p ++ U p x)).drop P) := by
      have h3 := hE _ _ htl hdl
      rw [List.take_append_drop] at h3
      exact h3
    rw [h2] at himg
    obtain ⟨h31, h32⟩ := List.append_inj himg (by rw [htl, hp])
    rw [h31] at h32
    exact h32
  · show (compC (constPre p M) G).size = G.size + (2 * P + M)
    rw [size_compC]
    show (constGates p.reverse).length + (List.range' 0 (p.length + M)).length + G.size
        = G.size + (2 * P + M)
    rw [length_constGates, List.length_reverse, List.length_range', hp]
    omega

end FGOWF

#print axioms FGOWF.inverter_of_program

#check @FGOWF.inverter_of_program
