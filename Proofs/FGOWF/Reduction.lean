import Proofs.FGOWF.Programs

/-!
The reduction: a circuit that inverts `f` on every image point, together with a
circuit for `f`, gives a circuit deciding membership in the range of `f`, with an
additive overhead that is linear in the input and output lengths.

`MCircuit`, `Computes` and `Inverts` are defined in `Statements/Circuits.lean`.
-/

namespace FGOWF

namespace MCircuit

theorem length_eval (C : MCircuit) (s : List Bool) : (C.eval s).length = C.outs.length := by
  simp [eval]

end MCircuit

theorem map_getD_range' (pre y : List Bool) :
    (List.range' pre.length y.length).map (fun p => (pre ++ y).getD p false) = y := by
  induction y generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    have h0 : (pre ++ v :: vs).getD pre.length false = v := by
      have h := getD_app_right pre (v :: vs) 0
      rw [Nat.add_zero] at h
      rw [h]
      rfl
    have h1 := ih (pre ++ [v])
    have e : (pre ++ [v]).length = pre.length + 1 := by simp
    rw [e] at h1
    have e2 : pre ++ [v] ++ vs = pre ++ v :: vs := by simp
    rw [e2] at h1
    show List.map _ (List.range' pre.length (vs.length + 1)) = _
    rw [List.range'_succ, List.map_cons, h0, h1]

theorem all_zipWith_beq (y z : List Bool) (h : y.length = z.length) :
    ((List.zipWith (fun a b => a == b) y z).all (fun x => x) = true) ↔ y = z := by
  induction y generalizing z with
  | nil =>
    cases z with
    | nil => simp
    | cons b bs => simp at h
  | cons a as ih =>
    cases z with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      have := ih bs h'
      simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, this,
        List.cons.injEq]

/-- The range-decider program built from a forward circuit `F` and an inverter `G`. -/
def deciderGates (n N : Nat) (F G : MCircuit) : List Gate :=
  G.gates ++ fetch G.outs ++ F.gates ++ fetch F.outs
    ++ fetch (List.range' (n + F.size + N + G.size) n)
    ++ zipAt (fun a b => a == b) 0 n n ++ allAt 0 n

theorem range_decider (n N : Nat) (f : List Bool → List Bool)
    (hf : ∀ x, x.length = N → (f x).length = n) (hn : 0 < n)
    (F G : MCircuit) (hF : F.Computes N f) (hG : G.Inverts n N f) :
    WF (deciderGates n N F G) n ∧
    (deciderGates n N F G).length = G.size + F.size + N + 4 * n + 1 ∧
    ∀ y, y.length = n →
      (output (deciderGates n N F G) y = true ↔ ∃ x, x.length = N ∧ f x = y) := by
  obtain ⟨⟨hFwf, hFouts⟩, hFc⟩ := hF
  obtain ⟨⟨hGwf, hGouts⟩, hGlen, hGc⟩ := hG
  -- the forward circuit has exactly `n` outputs
  have hFlen : F.outs.length = n := by
    have h1 := hFc (List.replicate N false) (by simp)
    have h2 := hf (List.replicate N false) (by simp)
    rw [← h1, MCircuit.length_eval] at h2
    exact h2
  refine ⟨?_, ?_, ?_⟩
  · -- well-formedness
    unfold deciderGates
    simp only [WF_append, List.length_append, length_fetch, length_zipAt, List.length_range',
      hGlen, hFlen]
    refine ⟨⟨⟨⟨⟨⟨hGwf, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact WF_fetch _ _ (fun p hp => by have := hGouts p hp; omega)
    · exact WF_mono _ _ _ hFwf (by omega)
    · exact WF_fetch _ _ (fun p hp => by have := hFouts p hp; omega)
    · refine WF_fetch _ _ (fun p hp => ?_)
      rw [List.mem_range'_1] at hp
      simp only [MCircuit.size] at hp ⊢
      omega
    · exact WF_zipAt _ _ _ _ _ (by omega) (by omega)
    · exact WF_allAt _ _ _ (by omega) (by omega)
  · -- size
    unfold deciderGates
    simp only [List.length_append, length_fetch, length_zipAt, length_allAt, List.length_range',
      hGlen, hFlen, MCircuit.size]
    omega
  · -- correctness
    intro y hy
    -- phase 1: the inverter
    obtain ⟨T1, hT1, hS1⟩ := run_split G.gates y
    -- phase 2: fetch the inverter's outputs
    have hx'len : (G.eval y).length = N := by rw [MCircuit.length_eval, hGlen]
    have h2 : run (fetch G.outs) (run G.gates y) = G.eval y ++ run G.gates y := by
      rw [run_fetch]; rfl
    -- phase 3: run the forward circuit on them
    have h3 : run F.gates (G.eval y ++ run G.gates y) = run F.gates (G.eval y) ++ run G.gates y :=
      run_frame _ _ _ (by rw [hx'len]; exact hFwf)
    have hF3len : (run F.gates (G.eval y)).length = F.gates.length + N := by
      rw [length_run, hx'len]
    -- phase 4: fetch the forward circuit's outputs
    have h4 : run (fetch F.outs) (run F.gates (G.eval y) ++ run G.gates y)
        = f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y) := by
      rw [run_fetch]
      congr 1
      rw [← hFc (G.eval y) hx'len]
      show List.map _ F.outs = List.map _ F.outs
      apply List.map_congr_left
      intro p hp
      exact getD_app_left _ _ p (by rw [hF3len]; exact hFouts p hp)
    have hzlen : (f (G.eval y)).length = n := hf _ hx'len
    -- phase 5: fetch the original input
    have h5 : run (fetch (List.range' (n + F.size + N + G.size) n))
          (f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y))
        = y ++ (f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y)) := by
      rw [run_fetch]
      congr 1
      have e : f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y)
          = (f (G.eval y) ++ run F.gates (G.eval y) ++ T1) ++ y := by
        rw [hS1]; simp
      have el : (f (G.eval y) ++ run F.gates (G.eval y) ++ T1).length
          = n + F.size + N + G.size := by
        simp only [List.length_append, hzlen, hF3len, hT1, MCircuit.size]
        omega
      rw [e, ← el]
      have h := map_getD_range' (f (G.eval y) ++ run F.gates (G.eval y) ++ T1) y
      rw [hy] at h
      exact h
    -- phase 6: compare
    have h6 : run (zipAt (fun a b => a == b) 0 n n)
          (y ++ (f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y)))
        = List.zipWith (fun a b => a == b) y (f (G.eval y))
            ++ (y ++ (f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y))) := by
      apply run_zipAt _ n 0 n _ y (f (G.eval y)) hy hzlen
      · intro t ht
        rw [Nat.zero_add]
        exact getD_app_left _ _ t (by rw [hy]; exact ht)
      · intro t ht
        have h := getD_app_right y (f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y)) t
        rw [hy] at h
        rw [h]
        exact getD_app_left _ _ t (by rw [hzlen]; exact ht)
    -- phase 7: conjunction
    have hzip : (List.zipWith (fun a b => a == b) y (f (G.eval y))).length = n := by
      simp [hy, hzlen]
    have h7 : (run (allAt 0 n)
          (List.zipWith (fun a b => a == b) y (f (G.eval y))
            ++ (y ++ (f (G.eval y) ++ (run F.gates (G.eval y) ++ run G.gates y))))).headD false
        = (List.zipWith (fun a b => a == b) y (f (G.eval y))).all (fun x => x) := by
      apply head_run_allAt n 0 _ _ hzip
      intro t ht
      rw [Nat.zero_add]
      exact getD_app_left _ _ t (by rw [hzip]; exact ht)
    have hout : output (deciderGates n N F G) y
        = (List.zipWith (fun a b => a == b) y (f (G.eval y))).all (fun x => x) := by
      unfold output deciderGates
      rw [run_append, run_append, run_append, run_append, run_append, run_append,
        h2, h3, h4, h5, h6, h7]
    rw [hout, all_zipWith_beq y (f (G.eval y)) (by rw [hy, hzlen])]
    constructor
    · intro h
      exact ⟨G.eval y, hx'len, h.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hGc x hx).symm

end FGOWF
