import Proofs.FGOWF.ForwardLemmas

/-!
Every function of `n + 1` bits has a straight-line program (Shannon expansion), so every map
has a circuit, and the planting map has an inverter: the lower bound of `Final.lean` is not
vacuous.
-/

namespace FGOWF

/-- Shannon expansion: a program on inputs of length `n + 1` whose top value is `φ y`. -/
def univ : Nat → (List Bool → Bool) → List Gate
  | 0, φ => [⟨fun a _ => φ [a], 0, 0⟩]
  | n + 1, φ =>
    fetch (List.range' 1 (n + 1)) ++ univ n (fun r => φ (true :: r))
      ++ fetch (List.range' (univ n (fun r => φ (true :: r))).length (n + 1))
      ++ univ n (fun r => φ (false :: r))
      ++ [⟨fun x y => x && y,
            (univ n (fun r => φ (false :: r))).length + (n + 1)
              + (univ n (fun r => φ (true :: r))).length + (n + 1),
            (univ n (fun r => φ (false :: r))).length + (n + 1)⟩,
          ⟨fun x y => !x && y,
            (univ n (fun r => φ (false :: r))).length + (n + 1)
              + (univ n (fun r => φ (true :: r))).length + (n + 1) + 1, 1⟩,
          ⟨fun x y => x || y, 0, 1⟩]

theorem univ_length_pos : ∀ (n : Nat) (φ : List Bool → Bool), 0 < (univ n φ).length
  | 0, _ => by simp [univ]
  | n + 1, φ => by
    rw [univ.eq_2]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem univ_WF : ∀ (n : Nat) (φ : List Bool → Bool), WF (univ n φ) (n + 1)
  | 0, _ => by simp [univ, WF]
  | n + 1, φ => by
    have w1 := univ_WF n (fun r => φ (true :: r))
    have w0 := univ_WF n (fun r => φ (false :: r))
    rw [univ.eq_2]
    simp only [WF_append, List.length_append, length_fetch, List.length_range']
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact WF_fetch _ _ (fun p hp => by rw [List.mem_range'_1] at hp; omega)
    · exact WF_mono _ _ _ w1 (by omega)
    · exact WF_fetch _ _ (fun p hp => by rw [List.mem_range'_1] at hp; omega)
    · exact WF_mono _ _ _ w0 (by omega)
    · simp only [WF]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

theorem getD_ne_nil_zero (T r : List Bool) (h : 0 < T.length) :
    (T ++ r).getD 0 false = T.headD false := by
  rw [getD_app_left T r 0 h, getD_zero_eq_headD]

theorem univ_head : ∀ (n : Nat) (φ : List Bool → Bool) (y : List Bool), y.length = n + 1 →
    (run (univ n φ) y).headD false = φ y
  | 0, φ, y, hy => by
    match y, hy with
    | [a], _ => rfl
  | n + 1, φ, y, hy => by
    match y, hy with
    | a :: rest, hy =>
      have hr : rest.length = n + 1 := by simpa using hy
      have ih1 := univ_head n (fun r => φ (true :: r)) rest hr
      have ih0 := univ_head n (fun r => φ (false :: r)) rest hr
      have w1 := univ_WF n (fun r => φ (true :: r))
      have w0 := univ_WF n (fun r => φ (false :: r))
      have p1 := univ_length_pos n (fun r => φ (true :: r))
      have p0 := univ_length_pos n (fun r => φ (false :: r))
      rw [univ.eq_2]
      generalize univ n (fun r => φ (true :: r)) = P1 at ih1 w1 p1 ⊢
      generalize univ n (fun r => φ (false :: r)) = P0 at ih0 w0 p0 ⊢
      obtain ⟨T1, hT1l, hT1⟩ := run_split P1 rest
      obtain ⟨T0, hT0l, hT0⟩ := run_split P0 rest
      -- stage A: copy `rest` to the top
      have hA : run (fetch (List.range' 1 (n + 1))) (a :: rest) = rest ++ (a :: rest) := by
        rw [run_fetch]
        congr 1
        have := map_getD_range'_mid [a] rest []
        simp only [List.append_nil, List.singleton_append, List.length_singleton, hr] at this
        exact this
      -- stage B: run `P1` on the copy
      have hB : run P1 (rest ++ (a :: rest)) = (T1 ++ rest) ++ (a :: rest) := by
        rw [run_frame P1 rest (a :: rest) (by rw [hr]; exact w1), hT1]
      -- stage C: copy `rest` again
      have hC : run (fetch (List.range' P1.length (n + 1))) ((T1 ++ rest) ++ (a :: rest))
          = rest ++ ((T1 ++ rest) ++ (a :: rest)) := by
        rw [run_fetch]
        congr 1
        have := map_getD_range'_mid T1 rest (a :: rest)
        rw [hT1l, hr] at this
        rw [List.append_assoc]
        exact this
      -- stage D: run `P0` on the copy
      have hD : run P0 (rest ++ ((T1 ++ rest) ++ (a :: rest)))
          = (T0 ++ rest) ++ ((T1 ++ rest) ++ (a :: rest)) := by
        rw [run_frame P0 rest _ (by rw [hr]; exact w0), hT0]
      rw [run_append, run_append, run_append, run_append, hA, hB, hC, hD]
      -- the three final gates
      have hS0 : ((T0 ++ rest) ++ ((T1 ++ rest) ++ (a :: rest))).getD 0 false = φ (false :: rest) := by
        rw [getD_ne_nil_zero _ _ (by rw [List.length_append]; omega), ← hT0, ih0]
      have hS1 : ((T0 ++ rest) ++ ((T1 ++ rest) ++ (a :: rest))).getD (P0.length + (n + 1)) false
          = φ (true :: rest) := by
        have e : P0.length + (n + 1) = (T0 ++ rest).length + 0 := by
          simp [List.length_append, hT0l, hr]
        rw [e, getD_app_right, getD_ne_nil_zero _ _ (by rw [List.length_append]; omega), ← hT1, ih1]
      have hSa : ((T0 ++ rest) ++ ((T1 ++ rest) ++ (a :: rest))).getD
          (P0.length + (n + 1) + P1.length + (n + 1)) false = a := by
        have e : P0.length + (n + 1) + P1.length + (n + 1)
            = (T0 ++ rest).length + ((T1 ++ rest).length + 0) := by
          simp only [List.length_append, hT0l, hT1l, hr]
          omega
        rw [e, getD_app_right, getD_app_right]
        rfl
      simp only [run, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ]
      rw [hS0, hS1, hSa]
      cases a <;> simp

/-! ### Several outputs -/

/-- A circuit with one output per function in the list, on inputs of length `n + 1`. -/
def univMC (n : Nat) : List (List Bool → Bool) → MCircuit
  | [] => ⟨[], []⟩
  | φ :: φs =>
    ⟨(univMC n φs).gates ++ (fetch (List.range' (univMC n φs).gates.length (n + 1)) ++ univ n φ),
     0 :: (univMC n φs).outs.map (· + ((n + 1) + (univ n φ).length))⟩

theorem univMC_spec (n : Nat) : ∀ (φs : List (List Bool → Bool)),
    (univMC n φs).WFOn (n + 1) ∧ (univMC n φs).outs.length = φs.length ∧
      ∀ y, y.length = n + 1 → (univMC n φs).eval y = φs.map (fun φ => φ y)
  | [] => ⟨⟨trivial, fun p hp => by simp [univMC] at hp⟩, rfl, fun _ _ => rfl⟩
  | φ :: φs => by
    obtain ⟨⟨hwf, hout⟩, hlen, heval⟩ := univMC_spec n φs
    have hwφ := univ_WF n φ
    have hpos := univ_length_pos n φ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show WF ((univMC n φs).gates ++ (fetch (List.range' (univMC n φs).gates.length (n + 1))
        ++ univ n φ)) (n + 1)
      rw [WF_append, WF_append, length_fetch, List.length_range']
      refine ⟨hwf, WF_fetch _ _ (fun p hp => by rw [List.mem_range'_1] at hp; omega),
        WF_mono _ _ _ hwφ (by omega)⟩
    · intro p hp
      show p < ((univMC n φs).gates ++ (fetch (List.range' (univMC n φs).gates.length (n + 1))
        ++ univ n φ)).length + (n + 1)
      simp only [List.length_append, length_fetch, List.length_range']
      simp only [univMC, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · omega
      · have := hout q hq
        omega
    · simp [univMC, hlen]
    · intro y hy
      obtain ⟨R, hRl, hR⟩ := run_split (univMC n φs).gates y
      have hF : run (fetch (List.range' (univMC n φs).gates.length (n + 1))) (R ++ y) = y ++ (R ++ y) := by
        rw [run_fetch]
        congr 1
        have := map_getD_range'_mid R y []
        rw [hRl, hy, List.append_nil] at this
        exact this
      have hU : run (univ n φ) (y ++ (R ++ y)) = run (univ n φ) y ++ (R ++ y) :=
        run_frame _ y _ (by rw [hy]; exact hwφ)
      have hrun : run ((univMC n φs).gates ++ (fetch (List.range' (univMC n φs).gates.length (n + 1))
          ++ univ n φ)) y = run (univ n φ) y ++ (R ++ y) := by
        rw [run_append, run_append, hR, hF, hU]
      have hUl : (run (univ n φ) y).length = (n + 1) + (univ n φ).length := by
        rw [length_run, hy]; omega
      show List.map (fun p => (run ((univMC n φs).gates ++ (fetch (List.range' (univMC n φs).gates.length
        (n + 1)) ++ univ n φ)) y).getD p false) (0 :: (univMC n φs).outs.map (· + ((n + 1) + (univ n φ).length)))
        = φ y :: φs.map (fun φ => φ y)
      rw [hrun, List.map_cons, List.map_map]
      congr 1
      · rw [getD_ne_nil_zero _ _ (by rw [hUl]; omega), univ_head n φ y hy]
      · rw [← heval y hy]
        apply List.map_congr_left
        intro p hp
        show (run (univ n φ) y ++ (R ++ y)).getD (p + ((n + 1) + (univ n φ).length)) false
          = (run (univMC n φs).gates y).getD p false
        rw [← hUl, Nat.add_comm, getD_app_right, hR]

/-- Every map on inputs of length `n + 1` is computed by some circuit. -/
theorem exists_circuit (n N : Nat) (g : List Bool → List Bool)
    (hg : ∀ y, y.length = n + 1 → (g y).length = N) :
    ∃ C : MCircuit, C.WFOn (n + 1) ∧ C.outs.length = N ∧ ∀ y, y.length = n + 1 → C.eval y = g y := by
  obtain ⟨hwf, hlen, heval⟩ := univMC_spec n ((List.range N).map (fun j y => (g y).getD j false))
  refine ⟨_, hwf, by rw [hlen, List.length_map, List.length_range], fun y hy => ?_⟩
  rw [heval y hy, List.map_map]
  apply List.ext_getElem
  · simp [hg y hy]
  · intro i h1 h2
    simp [List.getElem_range, List.getD_eq_getElem?_getD] at h1 ⊢
    simp [List.getElem?_eq_getElem (by rw [hg y hy]; omega)]

/-- **Non-vacuity.** The planting map has an inverter (of exponential size, by Shannon
expansion), so `MCircuit.Inverts` is satisfiable and the lower bound is not vacuous. -/
theorem inverter_exists (k m : Nat) (hk : 0 < k) (hm : 2 ≤ m) :
    ∃ G : MCircuit, G.Inverts (k * m) (k + m + k * m) (plant k m) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, k * m = n + 1 := ⟨k * m - 1, by have := Nat.mul_pos hk (by omega : 0 < m); omega⟩
  let g : List Bool → List Bool := fun y =>
    if h : ∃ x, x.length = k + m + k * m ∧ plant k m x = y then Classical.choose h
    else List.replicate (k + m + k * m) false
  have hg : ∀ y, y.length = n + 1 → (g y).length = k + m + k * m := by
    intro y _
    simp only [g]
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · simp
  obtain ⟨C, hwf, hlen, heval⟩ := exists_circuit n (k + m + k * m) g hg
  refine ⟨C, by rw [hn]; exact hwf, hlen, fun x hx => ?_⟩
  have hy : (plant k m x).length = n + 1 := by rw [length_plant k m hm x hx, hn]
  rw [heval _ hy]
  have h : ∃ x', x'.length = k + m + k * m ∧ plant k m x' = plant k m x := ⟨x, hx, rfl⟩
  simp only [g]
  split
  · rename_i h'
    exact (Classical.choose_spec h').2
  · exact absurd h ‹_›

/-- The inverters quantified over in `fine_grained_gap` exist, for every `w ≥ 1`. -/
theorem inverter_exists_plant (w : Nat) (hw : 1 ≤ w) :
    ∃ G : MCircuit, G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w)) := by
  have hm : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  exact inverter_exists (2 * w) (2 ^ w) (by omega) hm

end FGOWF
