import Proofs.FGOWF.Universal

/-!
A constant-factor inversion gap that uses nothing from the November 2026 preprints.

`chain k` is a linear permutation of `2k` bits (Hiltgen, 1992): the `2k - 1` differences of
neighbouring bits, followed by `x₀ ⊕ x_k ⊕ x_{2k-1}`. It has a circuit with `2k + 1` gates.
Every circuit that inverts it on all outputs has at least `3k - 2` gates, over all binary
gates. The proof is a dependency count:

* the value at a gate depends on at most (number of earlier gates) + 2 inputs;
* each output of an inverter depends on at least `k` inputs, and the `2k` outputs are
  different functions, so they sit at `2k` different gates;
* hence the earliest output gate is preceded by `k - 2` gates and followed by `2k - 1`.

Core Lean 4 only. The stated form is `Statements.ConstantFactorGap`
(`Statements/ConstantFactor.lean`, proved in `Proofs/ConstantFactor.lean`).
-/

namespace FGOWF

/-! ### How many inputs a gate can depend on -/

/-- Dropping the zeros of a list that contains zero shortens it. -/
theorem length_filter_ne_zero (S : List Nat) (h : 0 ∈ S) :
    (S.filter (fun p => p != 0)).length + 1 ≤ S.length := by
  induction S with
  | nil => simp at h
  | cons a S ih =>
    by_cases ha : a = 0
    · subst ha
      have := List.length_filter_le (fun p => p != 0) S
      simp only [List.filter, List.length_cons]
      simp
      omega
    · have h' : 0 ∈ S := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      have := ih h'
      have hb : (a != 0) = true := by simp [ha]
      simp only [List.filter, hb, List.length_cons]
      omega

/-- The top of the stack after running `gs` depends on at most `gs.length + 1` positions of
the input stack. -/
theorem top_support (gs : List Gate) :
    ∃ S : List Nat, S.length ≤ gs.length + 1 ∧
      ∀ s s' : List Bool, (∀ p ∈ S, s.getD p false = s'.getD p false) →
        (run gs s).getD 0 false = (run gs s').getD 0 false := by
  induction gs with
  | nil => exact ⟨[0], by simp, fun s s' h => h 0 (by simp)⟩
  | cons g gs ih =>
    obtain ⟨S', hlen, hS'⟩ := ih
    have hshift : ∀ (S : List Nat) (s s' : List Bool) (v v' : Bool),
        (∀ p ∈ (S'.filter (fun p => p != 0)).map (fun p => p - 1), p ∈ S) →
        (∀ p ∈ S, s.getD p false = s'.getD p false) →
        (0 ∈ S' → v = v') →
        ∀ p ∈ S', (v :: s).getD p false = (v' :: s').getD p false := by
      intro S s s' v v' hsub hag hv p hp
      cases p with
      | zero => simpa using hv hp
      | succ p =>
        have hm : p ∈ (S'.filter (fun p => p != 0)).map (fun p => p - 1) :=
          List.mem_map.mpr ⟨p + 1, List.mem_filter.mpr ⟨hp, by simp⟩, by simp⟩
        simpa using hag p (hsub p hm)
    by_cases h0 : 0 ∈ S'
    · refine ⟨g.i :: g.j :: (S'.filter (fun p => p != 0)).map (fun p => p - 1), ?_, ?_⟩
      · have := length_filter_ne_zero S' h0
        simp only [List.length_cons, List.length_map]
        omega
      · intro s s' h
        show (run gs (g.op (s.getD g.i false) (s.getD g.j false) :: s)).getD 0 false
          = (run gs (g.op (s'.getD g.i false) (s'.getD g.j false) :: s')).getD 0 false
        apply hS'
        apply hshift _ s s' _ _ (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) h
        intro _
        rw [h g.i (by simp), h g.j (by simp)]
    · refine ⟨(S'.filter (fun p => p != 0)).map (fun p => p - 1), ?_, ?_⟩
      · have := List.length_filter_le (fun p => p != 0) S'
        simp only [List.length_cons, List.length_map]
        omega
      · intro s s' h
        show (run gs (g.op (s.getD g.i false) (s.getD g.j false) :: s)).getD 0 false
          = (run gs (g.op (s'.getD g.i false) (s'.getD g.j false) :: s')).getD 0 false
        apply hS'
        exact hshift _ s s' _ _ (fun p hp => hp) h (fun h => absurd h h0)

/-- Position `q` of the final stack, when it holds a gate value, depends on at most
`gs.length - q + 1` positions of the input. -/
theorem pos_support (gs : List Gate) (q : Nat) (hq : q < gs.length) :
    ∃ S : List Nat, S.length + q ≤ gs.length + 1 ∧
      ∀ s s' : List Bool, (∀ p ∈ S, s.getD p false = s'.getD p false) →
        (run gs s).getD q false = (run gs s').getD q false := by
  obtain ⟨S, hlen, hS⟩ := top_support (gs.take (gs.length - q))
  refine ⟨S, ?_, ?_⟩
  · have e : (gs.take (gs.length - q)).length = gs.length - q := by
      rw [List.length_take]; omega
    omega
  · intro s s' h
    have key : ∀ u : List Bool, (run gs u).getD q false
        = (run (gs.take (gs.length - q)) u).getD 0 false := by
      intro u
      obtain ⟨t, ht, hrun⟩ :=
        run_split (gs.drop (gs.length - q)) (run (gs.take (gs.length - q)) u)
      have ht' : t.length = q := by rw [ht, List.length_drop]; omega
      have h1 : run gs u = t ++ run (gs.take (gs.length - q)) u := by
        calc run gs u = run (gs.take (gs.length - q) ++ gs.drop (gs.length - q)) u := by
              rw [List.take_append_drop]
          _ = t ++ run (gs.take (gs.length - q)) u := by rw [run_append, hrun]
      rw [h1]
      have h2 := getD_app_right t (run (gs.take (gs.length - q)) u) 0
      rw [Nat.add_zero, ht'] at h2
      exact h2
    rw [key s, key s']
    exact hS s s' h

/-- A duplicate-free list contained in another list is not longer. -/
theorem nodup_subset_length :
    ∀ (W S : List Nat), W.Nodup → (∀ p ∈ W, p ∈ S) → W.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | a :: W, S, hnd, hsub => by
    have ha : a ∈ S := hsub a (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have ih := nodup_subset_length W (S.erase a) hnd'.2 (fun p hp => by
      have hne : p ≠ a := fun h => hnd'.1 (h ▸ hp)
      exact (List.mem_erase_of_ne hne).mpr (hsub p (List.mem_cons_of_mem _ hp)))
    have hl := List.length_erase_of_mem ha
    have hpos : 0 < S.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- **Dependency bound.** If the outputs of a circuit sit at distinct positions and each of
them depends on at least `w ≥ 2` inputs, the circuit has at least `m + w - 2` gates, where
`m` is the number of outputs. -/
theorem size_ge_of_dependence (G : MCircuit) (w : Nat) (hw : 2 ≤ w)
    (hne : G.outs ≠ []) (hnd : G.outs.Nodup)
    (hdep : ∀ q ∈ G.outs, ∃ W : List Nat, W.Nodup ∧ w ≤ W.length ∧
      ∀ p ∈ W, ∃ s s' : List Bool, (∀ r, r ≠ p → s.getD r false = s'.getD r false) ∧
        (run G.gates s).getD q false ≠ (run G.gates s').getD q false) :
    G.outs.length + w ≤ G.size + 2 := by
  have hpos : ∀ q ∈ G.outs, q + w ≤ G.gates.length + 1 := by
    intro q hq
    obtain ⟨W, hWnd, hWlen, hW⟩ := hdep q hq
    by_cases hlt : q < G.gates.length
    · obtain ⟨S, hSlen, hS⟩ := pos_support G.gates q hlt
      have hsub : ∀ p ∈ W, p ∈ S := by
        intro p hp
        by_cases hpS : p ∈ S
        · exact hpS
        · exfalso
          obtain ⟨s, s', hag, hneq⟩ := hW p hp
          exact hneq (hS s s' (fun r hr => hag r (fun h => hpS (h ▸ hr))))
      have := nodup_subset_length W S hWnd hsub
      omega
    · -- an input position depends on one input only
      exfalso
      have hin : ∀ u : List Bool,
          (run G.gates u).getD q false = u.getD (q - G.gates.length) false := by
        intro u
        obtain ⟨t, ht, hrun⟩ := run_split G.gates u
        rw [hrun]
        have h2 := getD_app_right t u (q - G.gates.length)
        have e : t.length + (q - G.gates.length) = q := by omega
        rw [e] at h2
        exact h2
      match W, hWnd, hWlen, hW with
      | [], _, hl, _ => simp at hl; omega
      | [_], _, hl, _ => simp at hl; omega
      | a :: b :: _, hnd2, _, hW2 =>
        have hab : a ≠ b := by
          intro h
          have := (List.nodup_cons.mp hnd2).1
          simp [h] at this
        by_cases ha : a = q - G.gates.length
        · obtain ⟨s, s', hag, hneq⟩ := hW2 b (by simp)
          apply hneq
          rw [hin s, hin s']
          exact hag _ (fun h => hab (ha.trans h))
        · obtain ⟨s, s', hag, hneq⟩ := hW2 a (by simp)
          apply hneq
          rw [hin s, hin s']
          exact hag _ (fun h => ha h.symm)
  -- all output positions lie below `G.size + 2 - w`
  obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil G.outs hne
  have hw' := hpos q0 hq0
  have hsub : ∀ q ∈ G.outs, q ∈ List.range (G.gates.length + 2 - w) := by
    intro q hq
    have := hpos q hq
    rw [List.mem_range]
    omega
  have := nodup_subset_length G.outs (List.range (G.gates.length + 2 - w)) hnd hsub
  rw [List.length_range] at this
  show G.outs.length + w ≤ G.gates.length + 2
  omega

/-! ### The chain map

`chain` is defined in `Statements/Maps.lean`. -/

theorem length_chain (k : Nat) (hk : 1 ≤ k) (s : List Bool) : (chain k s).length = 2 * k := by
  simp only [chain, List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  omega

theorem getD_ge (l : List Bool) (i : Nat) (h : l.length ≤ i) : l.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem getD_map_range (F : Nat → Bool) (m i : Nat) (h : i < m) :
    ((List.range m).map F).getD i false = F i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem getD_chain_lt (k : Nat) (s : List Bool) (i : Nat) (h : i < 2 * k - 1) :
    (chain k s).getD i false = xor (s.getD i false) (s.getD (i + 1) false) := by
  unfold chain
  rw [getD_app_left _ _ i (by rw [List.length_map, List.length_range]; exact h)]
  exact getD_map_range _ _ _ h

theorem getD_chain_last (k : Nat) (s : List Bool) :
    (chain k s).getD (2 * k - 1) false
      = xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false) := by
  unfold chain
  have h := getD_app_right
    ((List.range (2 * k - 1)).map (fun i => xor (s.getD i false) (s.getD (i + 1) false)))
    [xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false)] 0
  rw [List.length_map, List.length_range, Nat.add_zero] at h
  rw [h]
  rfl

theorem bool_step (a b a' b' c c' : Bool) (h1 : xor a a' = xor c c')
    (h2 : xor a b = xor a' b') : xor b b' = xor c c' := by
  revert h1 h2
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases c <;> cases c' <;> decide

theorem bool_last (a a' b b' c c' : Bool) (hb : xor b b' = xor a a') (hc : xor c c' = xor a a')
    (hl : xor (xor a b) c = xor (xor a' b') c') : xor a a' = false := by
  revert hb hc hl
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> decide

theorem bool_eq_of_xor (a a' : Bool) (h : xor a a' = false) : a = a' := by
  revert h
  cases a <;> cases a' <;> decide

theorem ext_getD (a b : List Bool) (h : a.length = b.length)
    (hg : ∀ i, i < a.length → a.getD i false = b.getD i false) : a = b := by
  apply List.ext_getElem h
  intro i h1 h2
  have := hg i h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  exact this

/-- `chain k` is injective on inputs of length `2k`. -/
theorem chain_injective (k : Nat) (hk : 1 ≤ k) (x x' : List Bool)
    (hx : x.length = 2 * k) (hx' : x'.length = 2 * k) (h : chain k x = chain k x') :
    x = x' := by
  have hd : ∀ i, i < 2 * k - 1 →
      xor (x.getD i false) (x.getD (i + 1) false)
        = xor (x'.getD i false) (x'.getD (i + 1) false) := by
    intro i hi
    have := congrArg (fun l => l.getD i false) h
    simp only [getD_chain_lt k _ i hi] at this
    exact this
  have hl : xor (xor (x.getD 0 false) (x.getD k false)) (x.getD (2 * k - 1) false)
      = xor (xor (x'.getD 0 false) (x'.getD k false)) (x'.getD (2 * k - 1) false) := by
    have := congrArg (fun l => l.getD (2 * k - 1) false) h
    simp only [getD_chain_last] at this
    exact this
  have hconst : ∀ i, i < 2 * k →
      xor (x.getD i false) (x'.getD i false) = xor (x.getD 0 false) (x'.getD 0 false) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact bool_step _ _ _ _ _ _ (ih (by omega)) (hd i (by omega))
  have h0 : xor (x.getD 0 false) (x'.getD 0 false) = false :=
    bool_last _ _ _ _ _ _ (hconst k (by omega)) (hconst (2 * k - 1) (by omega)) hl
  apply ext_getD x x' (by omega)
  intro i hi
  have := hconst i (by omega)
  rw [h0] at this
  exact bool_eq_of_xor _ _ this

/-- An inverter of `chain k` returns the preimage. -/
theorem eval_chain_of_inverts (k : Nat) (hk : 1 ≤ k) (G : MCircuit)
    (hG : G.Inverts (2 * k) (2 * k) (chain k)) (x : List Bool) (hx : x.length = 2 * k) :
    G.eval (chain k x) = x := by
  obtain ⟨_, hlen, hinv⟩ := hG
  exact chain_injective k hk _ _ (by rw [MCircuit.length_eval, hlen]) hx (hinv x hx)

/-! ### Inputs that differ in one place -/

/-- Ones on the positions below `a`. -/
def stepUp (k a : Nat) : List Bool := (List.range (2 * k)).map (fun i => decide (i < a))

/-- Ones on the positions from `a` on. -/
def stepDown (k a : Nat) : List Bool := (List.range (2 * k)).map (fun i => decide (a ≤ i))

theorem length_stepUp (k a : Nat) : (stepUp k a).length = 2 * k := by
  simp [stepUp]

theorem length_stepDown (k a : Nat) : (stepDown k a).length = 2 * k := by
  simp [stepDown]

theorem getD_stepUp (k a i : Nat) :
    (stepUp k a).getD i false = decide (i < a ∧ i < 2 * k) := by
  by_cases h : i < 2 * k
  · unfold stepUp
    rw [getD_map_range _ _ _ h]
    exact decide_eq_decide.mpr ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
  · rw [getD_ge _ _ (by rw [length_stepUp]; omega)]
    exact (decide_eq_false (fun h' => h h'.2)).symm

theorem getD_stepDown (k a i : Nat) :
    (stepDown k a).getD i false = decide (a ≤ i ∧ i < 2 * k) := by
  by_cases h : i < 2 * k
  · unfold stepDown
    rw [getD_map_range _ _ _ h]
    exact decide_eq_decide.mpr ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
  · rw [getD_ge _ _ (by rw [length_stepDown]; omega)]
    exact (decide_eq_false (fun h' => h h'.2)).symm

theorem xor_decide_congr (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) :
    xor (decide P) (decide Q) = false := by
  rw [decide_eq_decide.mpr h]
  cases decide Q <;> rfl

/-- The image of the zero vector is zero. -/
theorem chain_zero (k : Nat) (hk : 1 ≤ k) (r : Nat) :
    (chain k (stepUp k 0)).getD r false = false := by
  by_cases h1 : r < 2 * k - 1
  · rw [getD_chain_lt k _ r h1, getD_stepUp, getD_stepUp]
    exact xor_decide_congr _ _ (by omega)
  · by_cases h2 : r = 2 * k - 1
    · subst h2
      rw [getD_chain_last, getD_stepUp, getD_stepUp, getD_stepUp]
      have e0 : decide (0 < 0 ∧ 0 < 2 * k) = false := decide_eq_false (by omega)
      have ek : decide (k < 0 ∧ k < 2 * k) = false := decide_eq_false (by omega)
      have el : decide (2 * k - 1 < 0 ∧ 2 * k - 1 < 2 * k) = false := decide_eq_false (by omega)
      rw [e0, ek, el]
      rfl
    · exact getD_ge _ _ (by rw [length_chain k hk]; omega)

/-- For `k ≤ p < 2k`, the vector with ones on positions `0..p` is mapped to a vector that is
zero off position `p`. -/
theorem chain_stepUp_off (k p : Nat) (hk : 1 ≤ k) (hp1 : k ≤ p) (hp2 : p < 2 * k)
    (r : Nat) (hr : r ≠ p) : (chain k (stepUp k (p + 1))).getD r false = false := by
  by_cases h1 : r < 2 * k - 1
  · rw [getD_chain_lt k _ r h1, getD_stepUp, getD_stepUp]
    exact xor_decide_congr _ _ (by omega)
  · by_cases h2 : r = 2 * k - 1
    · subst h2
      rw [getD_chain_last, getD_stepUp, getD_stepUp, getD_stepUp]
      have e0 : decide (0 < p + 1 ∧ 0 < 2 * k) = true := decide_eq_true (by omega)
      have ek : decide (k < p + 1 ∧ k < 2 * k) = true := decide_eq_true (by omega)
      have el : decide (2 * k - 1 < p + 1 ∧ 2 * k - 1 < 2 * k) = false :=
        decide_eq_false (by omega)
      rw [e0, ek, el]
      rfl
    · exact getD_ge _ _ (by rw [length_chain k hk]; omega)

/-- For `p < k`, the vector with ones on positions `p+1..2k-1` is mapped to a vector that is
zero off position `p`. -/
theorem chain_stepDown_off (k p : Nat) (hk : 1 ≤ k) (hp : p < k)
    (r : Nat) (hr : r ≠ p) : (chain k (stepDown k (p + 1))).getD r false = false := by
  by_cases h1 : r < 2 * k - 1
  · rw [getD_chain_lt k _ r h1, getD_stepDown, getD_stepDown]
    exact xor_decide_congr _ _ (by omega)
  · by_cases h2 : r = 2 * k - 1
    · subst h2
      rw [getD_chain_last, getD_stepDown, getD_stepDown, getD_stepDown]
      have e0 : decide (p + 1 ≤ 0 ∧ 0 < 2 * k) = false := decide_eq_false (by omega)
      have ek : decide (p + 1 ≤ k ∧ k < 2 * k) = true := decide_eq_true (by omega)
      have el : decide (p + 1 ≤ 2 * k - 1 ∧ 2 * k - 1 < 2 * k) = true :=
        decide_eq_true (by omega)
      rw [e0, ek, el]
      rfl
    · exact getD_ge _ _ (by rw [length_chain k hk]; omega)

theorem getD_eval (G : MCircuit) (y : List Bool) (j : Nat) (hj : j < G.outs.length) :
    (G.eval y).getD j false = (run G.gates y).getD (G.outs[j]) false := by
  unfold MCircuit.eval
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-- **Lower bound.** Every circuit that inverts `chain k` on all outputs has at least
`3k - 2` gates. -/
theorem chain_inverter_size (k : Nat) (hk : 2 ≤ k) (G : MCircuit)
    (hG : G.Inverts (2 * k) (2 * k) (chain k)) : 3 * k ≤ G.size + 2 := by
  have hk1 : 1 ≤ k := by omega
  have hev : ∀ x : List Bool, x.length = 2 * k → G.eval (chain k x) = x :=
    fun x hx => eval_chain_of_inverts k hk1 G hG x hx
  obtain ⟨_, hlen, _⟩ := hG
  have hval : ∀ (x : List Bool) (j : Nat) (hj : j < G.outs.length), x.length = 2 * k →
      (run G.gates (chain k x)).getD (G.outs[j]) false = x.getD j false := by
    intro x j hj hx
    rw [← getD_eval G _ j hj, hev x hx]
  have hnd : G.outs.Nodup := by
    show List.Pairwise (· ≠ ·) G.outs
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have h1 := hval (stepUp k (i + 1)) i hi (length_stepUp k _)
    have h2 := hval (stepUp k (i + 1)) j hj (length_stepUp k _)
    rw [heq, h2, getD_stepUp, getD_stepUp] at h1
    have e1 : decide (j < i + 1 ∧ j < 2 * k) = false := decide_eq_false (by omega)
    have e2 : decide (i < i + 1 ∧ i < 2 * k) = true := decide_eq_true (by omega)
    rw [e1, e2] at h1
    exact Bool.noConfusion h1
  have hne : G.outs ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hmain := size_ge_of_dependence G k hk hne hnd (by
    intro q hq
    obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.mp hq
    subst hjq
    have hj' : j < 2 * k := by rw [← hlen]; exact hj
    by_cases hjk : j ≤ k
    · refine ⟨List.range' k k, List.nodup_range' 1, by simp, ?_⟩
      intro p hp
      rw [List.mem_range'_1] at hp
      refine ⟨chain k (stepUp k 0), chain k (stepUp k (p + 1)), ?_, ?_⟩
      · intro r hr
        rw [chain_zero k hk1 r, chain_stepUp_off k p hk1 (by omega) (by omega) r hr]
      · rw [hval _ j hj (length_stepUp k _), hval _ j hj (length_stepUp k _),
          getD_stepUp, getD_stepUp]
        have e1 : decide (j < 0 ∧ j < 2 * k) = false := decide_eq_false (by omega)
        have e2 : decide (j < p + 1 ∧ j < 2 * k) = true := decide_eq_true (by omega)
        rw [e1, e2]
        decide
    · refine ⟨List.range k, List.nodup_range, by simp, ?_⟩
      intro p hp
      rw [List.mem_range] at hp
      refine ⟨chain k (stepUp k 0), chain k (stepDown k (p + 1)), ?_, ?_⟩
      · intro r hr
        rw [chain_zero k hk1 r, chain_stepDown_off k p hk1 hp r hr]
      · rw [hval _ j hj (length_stepUp k _), hval _ j hj (length_stepDown k _),
          getD_stepUp, getD_stepDown]
        have e1 : decide (j < 0 ∧ j < 2 * k) = false := decide_eq_false (by omega)
        have e2 : decide (p + 1 ≤ j ∧ j < 2 * k) = true := decide_eq_true (by omega)
        rw [e1, e2]
        decide)
  rw [hlen] at hmain
  omega

/-! ### The forward circuit -/

/-- `2k - 1` identical gates compute the differences, last one first; two more gates compute
the final output. -/
def chainGates (k : Nat) : List Gate :=
  List.replicate (2 * k - 1) ⟨xor, 2 * k - 2, 2 * k - 1⟩
    ++ [⟨xor, 2 * k - 1, 3 * k - 1⟩, ⟨xor, 0, 4 * k - 1⟩]

def chainCircuit (k : Nat) : MCircuit := ⟨chainGates k, List.range' 2 (2 * k - 1) ++ [0]⟩

theorem size_chainCircuit (k : Nat) (hk : 1 ≤ k) : (chainCircuit k).size = 2 * k + 1 := by
  simp only [MCircuit.size, chainCircuit, chainGates, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem WF_replicate (g : Gate) (t N : Nat) (hi : g.i < N) (hj : g.j < N) :
    WF (List.replicate t g) N := by
  induction t generalizing N with
  | zero => trivial
  | succ t ih => exact ⟨hi, hj, ih (N + 1) (by omega) (by omega)⟩

theorem run_diffs (k : Nat) (s : List Bool) :
    ∀ t, t ≤ 2 * k - 1 →
      run (List.replicate t (⟨xor, 2 * k - 2, 2 * k - 1⟩ : Gate)) s
        = (List.range' (2 * k - 1 - t) t).map
            (fun i => xor (s.getD i false) (s.getD (i + 1) false)) ++ s := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h := ih (by omega)
    have hlen : ((List.range' (2 * k - 1 - t) t).map
        (fun i => xor (s.getD i false) (s.getD (i + 1) false))).length = t := by
      rw [List.length_map, List.length_range']
    have hA := getD_app_right ((List.range' (2 * k - 1 - t) t).map
        (fun i => xor (s.getD i false) (s.getD (i + 1) false))) s (2 * k - 2 - t)
    have hB := getD_app_right ((List.range' (2 * k - 1 - t) t).map
        (fun i => xor (s.getD i false) (s.getD (i + 1) false))) s (2 * k - 1 - t)
    rw [hlen] at hA hB
    have eA : t + (2 * k - 2 - t) = 2 * k - 2 := by omega
    have eB : t + (2 * k - 1 - t) = 2 * k - 1 := by omega
    rw [eA] at hA
    rw [eB] at hB
    rw [List.replicate_succ', run_append, h]
    show xor (((List.range' (2 * k - 1 - t) t).map
          (fun i => xor (s.getD i false) (s.getD (i + 1) false)) ++ s).getD (2 * k - 2) false)
        (((List.range' (2 * k - 1 - t) t).map
          (fun i => xor (s.getD i false) (s.getD (i + 1) false)) ++ s).getD (2 * k - 1) false)
        :: ((List.range' (2 * k - 1 - t) t).map
          (fun i => xor (s.getD i false) (s.getD (i + 1) false)) ++ s) = _
    rw [hA, hB]
    have e1 : 2 * k - 1 - (t + 1) = 2 * k - 2 - t := by omega
    have e2 : 2 * k - 1 - t = 2 * k - 2 - t + 1 := by omega
    rw [e1, List.range'_succ, e2]
    rfl

theorem chainCircuit_computes (k : Nat) (hk : 1 ≤ k) :
    (chainCircuit k).Computes (2 * k) (chain k) := by
  have hl : (chainGates k).length = 2 * k + 1 := size_chainCircuit k hk
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show WF (List.replicate (2 * k - 1) ⟨xor, 2 * k - 2, 2 * k - 1⟩
        ++ [⟨xor, 2 * k - 1, 3 * k - 1⟩, ⟨xor, 0, 4 * k - 1⟩]) (2 * k)
    rw [WF_append]
    refine ⟨WF_replicate _ _ _ (by show 2 * k - 2 < 2 * k; omega)
      (by show 2 * k - 1 < 2 * k; omega), ?_⟩
    rw [List.length_replicate]
    exact ⟨by show 2 * k - 1 < _; omega, by show 3 * k - 1 < _; omega,
      by show 0 < _; omega, by show 4 * k - 1 < _; omega, trivial⟩
  · intro p hp
    show p < (chainGates k).length + 2 * k
    rw [hl]
    rcases List.mem_append.mp hp with h | h
    · rw [List.mem_range'_1] at h
      omega
    · have : p = 0 := by simpa using h
      omega
  · intro s hs
    have hD : ((List.range (2 * k - 1)).map
        (fun i => xor (s.getD i false) (s.getD (i + 1) false))).length = 2 * k - 1 := by
      rw [List.length_map, List.length_range]
    generalize hDdef : (List.range (2 * k - 1)).map
        (fun i => xor (s.getD i false) (s.getD (i + 1) false)) = D at hD
    have h1 : run (List.replicate (2 * k - 1) (⟨xor, 2 * k - 2, 2 * k - 1⟩ : Gate)) s
        = D ++ s := by
      have := run_diffs k s (2 * k - 1) (Nat.le_refl _)
      rw [Nat.sub_self, ← List.range_eq_range', hDdef] at this
      exact this
    have ha : (D ++ s).getD (2 * k - 1) false = s.getD 0 false := by
      have := getD_app_right D s 0
      rw [hD, Nat.add_zero] at this
      exact this
    have hb : (D ++ s).getD (3 * k - 1) false = s.getD k false := by
      have := getD_app_right D s k
      rw [hD, show 2 * k - 1 + k = 3 * k - 1 from by omega] at this
      exact this
    have hc : ∀ v : Bool, (v :: (D ++ s)).getD (4 * k - 1) false
        = s.getD (2 * k - 1) false := by
      intro v
      have := getD_app_right (v :: D) s (2 * k - 1)
      rw [List.length_cons, hD, show 2 * k - 1 + 1 + (2 * k - 1) = 4 * k - 1 from by omega]
        at this
      exact this
    have hrun : run (chainGates k) s
        = xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false)
          :: xor (s.getD 0 false) (s.getD k false) :: (D ++ s) := by
      unfold chainGates
      rw [run_append, h1]
      show xor ((xor ((D ++ s).getD (2 * k - 1) false) ((D ++ s).getD (3 * k - 1) false)
              :: (D ++ s)).getD 0 false)
            ((xor ((D ++ s).getD (2 * k - 1) false) ((D ++ s).getD (3 * k - 1) false)
              :: (D ++ s)).getD (4 * k - 1) false)
          :: xor ((D ++ s).getD (2 * k - 1) false) ((D ++ s).getD (3 * k - 1) false)
          :: (D ++ s) = _
      rw [hc, List.getD_cons_zero, ha, hb]
    show List.map (fun p => (run (chainGates k) s).getD p false)
        (List.range' 2 (2 * k - 1) ++ [0]) = chain k s
    rw [hrun, List.map_append]
    have hfirst : (List.range' 2 (2 * k - 1)).map
        (fun p => (xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false)
          :: xor (s.getD 0 false) (s.getD k false) :: (D ++ s)).getD p false) = D := by
      have h := map_getD_range'
        [xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false),
          xor (s.getD 0 false) (s.getD k false)] D
      rw [hD] at h
      have h' : (List.range' 2 (2 * k - 1)).map (fun p =>
          ([xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false),
            xor (s.getD 0 false) (s.getD k false)] ++ D).getD p false) = D := h
      refine Eq.trans (List.map_congr_left ?_) h'
      intro p hp
      rw [List.mem_range'_1] at hp
      have := getD_app_left
        ([xor (xor (s.getD 0 false) (s.getD k false)) (s.getD (2 * k - 1) false),
          xor (s.getD 0 false) (s.getD k false)] ++ D) s p
        (by rw [List.length_append, hD]; simp; omega)
      rw [← this]
      rfl
    rw [hfirst]
    unfold chain
    rw [hDdef]
    rfl

/-- **A constant-factor gap with no input from the preprints.** For `k ≥ 2` the map `chain k`
on `2k` bits has a circuit with `2k + 1` gates, and every circuit that inverts it on all
outputs has at least `3k - 2` gates. -/
theorem feeble_gap (k : Nat) (hk : 2 ≤ k) :
    (chainCircuit k).Computes (2 * k) (chain k) ∧ (chainCircuit k).size = 2 * k + 1 ∧
      ∀ G : MCircuit, G.Inverts (2 * k) (2 * k) (chain k) → 3 * k ≤ G.size + 2 :=
  ⟨chainCircuit_computes k (by omega), size_chainCircuit k (by omega),
    fun G hG => chain_inverter_size k hk G hG⟩

/-- Inverters of `chain k` exist, so the bound is not vacuous. -/
theorem chain_inverter_exists (k : Nat) (hk : 1 ≤ k) :
    ∃ G : MCircuit, G.Inverts (2 * k) (2 * k) (chain k) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 1 := ⟨2 * k - 1, by omega⟩
  let g : List Bool → List Bool := fun y =>
    if h : ∃ x, x.length = 2 * k ∧ chain k x = y then Classical.choose h
    else List.replicate (2 * k) false
  have hg : ∀ y, y.length = n + 1 → (g y).length = 2 * k := by
    intro y _
    simp only [g]
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · simp
  obtain ⟨C, hwf, hlen, heval⟩ := exists_circuit n (2 * k) g hg
  refine ⟨C, by rw [hn]; exact hwf, hlen, fun x hx => ?_⟩
  have hy : (chain k x).length = n + 1 := by rw [length_chain k hk x, hn]
  rw [heval _ hy]
  have h : ∃ x', x'.length = 2 * k ∧ chain k x' = chain k x := ⟨x, hx, rfl⟩
  simp only [g]
  split
  · rename_i h'
    exact (Classical.choose_spec h').2
  · exact absurd h ‹_›

end FGOWF

#print axioms FGOWF.feeble_gap

#print axioms FGOWF.chain_inverter_exists

#check @FGOWF.feeble_gap
