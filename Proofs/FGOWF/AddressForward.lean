import Proofs.FGOWF.Address
import Proofs.FGOWF.Final

/-!
An explicit circuit for the address form of the planting map.

A decoder turns the two `w`-bit addresses into the `2^w` selector bits, with `2w + 3` gates
per selector bit. The selector-form circuit of `Forward.lean` then runs on the rearranged
input. Total: `8n + 7m + 2w + 4` gates, where `m = 2^w` and `n = 2w·m`.
-/

namespace FGOWF

/-! ### Composition of circuits -/

/-- Run `C1`, copy its outputs to the top of the stack, then run `F` on them. -/
def compC (C1 F : MCircuit) : MCircuit := ⟨C1.gates ++ fetch C1.outs ++ F.gates, F.outs⟩

theorem compC_computes (N1 N2 : Nat) (h f : List Bool → List Bool) (C1 F : MCircuit)
    (hC1 : C1.Computes N1 h) (hlen : ∀ s, s.length = N1 → (h s).length = N2)
    (hF : F.Computes N2 f) :
    (compC C1 F).Computes N1 (fun s => f (h s)) := by
  obtain ⟨⟨hwf1, houts1⟩, hc1⟩ := hC1
  obtain ⟨⟨hwfF, houtsF⟩, hcF⟩ := hF
  have ho1 : C1.outs.length = N2 := by
    have h1 := hc1 (List.replicate N1 false) (by simp)
    have h2 := hlen (List.replicate N1 false) (by simp)
    rw [← h1, MCircuit.length_eval] at h2
    exact h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show WF (C1.gates ++ fetch C1.outs ++ F.gates) N1
    simp only [WF_append, List.length_append, length_fetch, ho1]
    refine ⟨⟨hwf1, ?_⟩, ?_⟩
    · exact WF_fetch _ _ (fun p hp => by have := houts1 p hp; omega)
    · exact WF_mono _ _ _ hwfF (by omega)
  · intro p hp
    show p < (C1.gates ++ fetch C1.outs ++ F.gates).length + N1
    have := houtsF p hp
    simp only [List.length_append, length_fetch, ho1]
    omega
  · intro s hs
    have hhs : (h s).length = N2 := hlen s hs
    have h2 : run (fetch C1.outs) (run C1.gates s) = h s ++ run C1.gates s := by
      rw [run_fetch, ← hc1 s hs]; rfl
    have h3 : run F.gates (h s ++ run C1.gates s) = run F.gates (h s) ++ run C1.gates s :=
      run_frame _ _ _ (by rw [hhs]; exact hwfF)
    have hlenF : (run F.gates (h s)).length = F.gates.length + N2 := by
      rw [length_run, hhs]
    show List.map (fun p => (run (C1.gates ++ fetch C1.outs ++ F.gates) s).getD p false) F.outs
        = f (h s)
    rw [run_append, run_append, h2, h3, ← hcF (h s) hhs]
    show List.map _ F.outs = List.map _ F.outs
    apply List.map_congr_left
    intro p hp
    exact getD_app_left _ _ p (by rw [hlenF]; exact houtsF p hp)

theorem size_compC (C1 F : MCircuit) :
    (compC C1 F).size = C1.size + C1.outs.length + F.size := by
  simp [compC, MCircuit.size, length_fetch]
  omega

/-! ### Comparing a block of the stack with constant bits -/

/-- Pushes `bs.length + 1` values; the last one (the top) says whether the block of length
`bs.length` at depth `p` equals `bs`. -/
def eqc : List Bool → Nat → List Gate
  | [], _ => [⟨fun _ _ => true, 0, 0⟩]
  | b :: bs, p => eqc bs (p + 1) ++ [⟨fun x y => x && (y == b), 0, p + bs.length + 1⟩]

theorem length_eqc (bs : List Bool) (p : Nat) : (eqc bs p).length = bs.length + 1 := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [eqc, ih]

theorem head_run_eqc (bs : List Bool) (p : Nat) (s a : List Bool) (ha : a.length = bs.length)
    (hpa : ∀ t, t < bs.length → s.getD (p + t) false = a.getD t false) :
    (run (eqc bs p) s).headD false = decide (a = bs) := by
  induction bs generalizing p a with
  | nil =>
    cases a with
    | nil => rfl
    | cons x xs => simp at ha
  | cons b bs ih =>
    match a, ha with
    | a0 :: a', ha =>
      have ha' : a'.length = bs.length := by simpa using ha
      have h1 := ih (p + 1) a' ha'
        (fun t ht => by
          have h := hpa (t + 1) (by simp; omega)
          have e : p + 1 + t = p + (t + 1) := by omega
          rw [e, h]; simp)
      obtain ⟨T, hT, hR⟩ := run_split (eqc bs (p + 1)) s
      rw [length_eqc] at hT
      have e2 : (run (eqc bs (p + 1)) s).getD (p + bs.length + 1) false = a0 := by
        rw [hR]
        have h := getD_app_right T s p
        rw [hT] at h
        have e : p + bs.length + 1 = bs.length + 1 + p := by omega
        rw [e, h]
        have h0 := hpa 0 (by simp)
        simpa using h0
      show (run (eqc bs (p + 1) ++ [⟨fun x y => x && (y == b), 0, p + bs.length + 1⟩]) s).headD
          false = _
      rw [run_append]
      show ((run (eqc bs (p + 1)) s).getD 0 false
          && ((run (eqc bs (p + 1)) s).getD (p + bs.length + 1) false == b)) = _
      rw [e2, getD_zero_eq_headD, h1]
      by_cases h1' : a' = bs <;> by_cases h2' : a0 = b <;> simp [h1', h2']

theorem WF_eqc (bs : List Bool) (p k : Nat) (hk : 0 < k) (hp : p + bs.length ≤ k) :
    WF (eqc bs p) k := by
  induction bs generalizing p with
  | nil => exact ⟨hk, hk, trivial⟩
  | cons b bs ih =>
    have hp' : p + (bs.length + 1) ≤ k := by simpa using hp
    show WF (eqc bs (p + 1) ++ [⟨fun x y => x && (y == b), 0, p + bs.length + 1⟩]) k
    rw [WF_append, length_eqc]
    refine ⟨ih (p + 1) (by omega), ?_, ?_, trivial⟩
    · show 0 < k + (bs.length + 1)
      omega
    · show p + bs.length + 1 < k + (bs.length + 1)
      omega

/-! ### One selector bit -/

/-- `(a = bits) || (c = bits)` for the blocks `a` at depth `pa` and `c` at depth `pc`.
Pushes `2 * bits.length + 3` values; the result is on top. -/
def selBit (bits : List Bool) (pa pc : Nat) : List Gate :=
  eqc bits pa ++ eqc bits (pc + (bits.length + 1))
    ++ [⟨fun x y => y || x, 0, bits.length + 1⟩]

theorem length_selBit (bits : List Bool) (pa pc : Nat) :
    (selBit bits pa pc).length = 2 * bits.length + 3 := by
  simp [selBit, length_eqc]; omega

theorem run_selBit (bits : List Bool) (pa pc : Nat) (S a c : List Bool)
    (ha : a.length = bits.length) (hc : c.length = bits.length)
    (hpa : ∀ t, t < bits.length → S.getD (pa + t) false = a.getD t false)
    (hpc : ∀ t, t < bits.length → S.getD (pc + t) false = c.getD t false) :
    ∃ J, J.length = 2 * bits.length + 2 ∧
      run (selBit bits pa pc) S = (decide (a = bits) || decide (c = bits)) :: (J ++ S) := by
  obtain ⟨T1, hT1, hR1⟩ := run_split (eqc bits pa) S
  rw [length_eqc] at hT1
  have h1 := head_run_eqc bits pa S a ha hpa
  obtain ⟨T2, hT2, hR2⟩ := run_split (eqc bits (pc + (bits.length + 1))) (T1 ++ S)
  rw [length_eqc] at hT2
  have h2 := head_run_eqc bits (pc + (bits.length + 1)) (T1 ++ S) c hc
    (fun t ht => by
      have e : pc + (bits.length + 1) + t = T1.length + (pc + t) := by rw [hT1]; omega
      rw [e, getD_app_right]
      exact hpc t ht)
  -- the two results, as stack positions
  have g0 : (T2 ++ (T1 ++ S)).getD 0 false = decide (c = bits) := by
    rw [getD_zero_eq_headD, ← hR2]; exact h2
  have g1 : (T2 ++ (T1 ++ S)).getD (bits.length + 1) false = decide (a = bits) := by
    have h := getD_app_right T2 (T1 ++ S) 0
    rw [hT2, Nat.add_zero] at h
    rw [h, getD_zero_eq_headD, ← hR1]; exact h1
  refine ⟨T2 ++ T1, by rw [List.length_append, hT1, hT2]; omega, ?_⟩
  show run (eqc bits pa ++ eqc bits (pc + (bits.length + 1))
      ++ [⟨fun x y => y || x, 0, bits.length + 1⟩]) S = _
  rw [run_append, run_append, hR1, hR2]
  show ((T2 ++ (T1 ++ S)).getD (bits.length + 1) false || (T2 ++ (T1 ++ S)).getD 0 false)
      :: (T2 ++ (T1 ++ S)) = _
  rw [g0, g1, List.append_assoc]

theorem WF_selBit (bits : List Bool) (pa pc k : Nat) (hk : 0 < k)
    (hpa : pa + bits.length ≤ k) (hpc : pc + bits.length ≤ k) :
    WF (selBit bits pa pc) k := by
  unfold selBit
  simp only [WF_append, length_eqc, List.length_append]
  refine ⟨⟨WF_eqc bits pa k hk hpa, WF_eqc bits _ _ (by omega) (by omega)⟩, ?_, ?_, trivial⟩
  · show 0 < k + (bits.length + 1 + (bits.length + 1))
    omega
  · show bits.length + 1 < k + (bits.length + 1 + (bits.length + 1))
    omega

/-! ### The decoder -/

/-- Selector bits for the targets `t0, t0 + 1, …, t0 + cnt - 1`, in this order. The address
blocks are at depths `pa` and `pc` when the program starts. -/
def dec (w : Nat) : Nat → Nat → Nat → Nat → List Gate
  | 0, _, _, _ => []
  | cnt + 1, t0, pa, pc =>
    selBit (natBits w t0) pa pc ++ dec w cnt (t0 + 1) (pa + (2 * w + 3)) (pc + (2 * w + 3))

theorem length_dec (w cnt t0 pa pc : Nat) : (dec w cnt t0 pa pc).length = cnt * (2 * w + 3) := by
  induction cnt generalizing t0 pa pc with
  | zero => simp [dec]
  | succ cnt ih =>
    simp only [dec, List.length_append, length_selBit, length_natBits, ih, Nat.succ_mul]
    omega

theorem WF_dec (w cnt t0 pa pc k : Nat) (hk : 0 < k) (hpa : pa + w ≤ k) (hpc : pc + w ≤ k) :
    WF (dec w cnt t0 pa pc) k := by
  induction cnt generalizing t0 pa pc k with
  | zero => trivial
  | succ cnt ih =>
    show WF (selBit (natBits w t0) pa pc
      ++ dec w cnt (t0 + 1) (pa + (2 * w + 3)) (pc + (2 * w + 3))) k
    rw [WF_append, length_selBit, length_natBits]
    exact ⟨WF_selBit _ _ _ _ hk (by rw [length_natBits]; exact hpa)
        (by rw [length_natBits]; exact hpc),
      ih (t0 + 1) _ _ _ (by omega) (by omega) (by omega)⟩

theorem getD_cons_app_shift (v : Bool) (J S : List Bool) (q i : Nat) (hJ : J.length + 1 = q) :
    (v :: (J ++ S)).getD (i + q) false = S.getD i false := by
  have h := getD_app_right (v :: J) S i
  have e : (v :: J).length + i = i + q := by simp; omega
  rw [e] at h
  exact h

theorem run_dec (w cnt t0 pa pc : Nat) (S a c : List Bool)
    (ha : a.length = w) (hc : c.length = w)
    (hpa : ∀ t, t < w → S.getD (pa + t) false = a.getD t false)
    (hpc : ∀ t, t < w → S.getD (pc + t) false = c.getD t false) :
    ∃ T, T.length = cnt * (2 * w + 3) ∧ run (dec w cnt t0 pa pc) S = T ++ S ∧
      ∀ j, j < cnt → T.getD ((cnt - 1 - j) * (2 * w + 3)) false
        = (decide (a = natBits w (t0 + j)) || decide (c = natBits w (t0 + j))) := by
  induction cnt generalizing t0 pa pc S with
  | zero => exact ⟨[], by simp, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ cnt ih =>
    obtain ⟨J, hJ, hR⟩ := run_selBit (natBits w t0) pa pc S a c
      (by rw [length_natBits]; exact ha) (by rw [length_natBits]; exact hc)
      (by rw [length_natBits]; exact hpa) (by rw [length_natBits]; exact hpc)
    rw [length_natBits] at hJ
    obtain ⟨T, hT, hRT, hget⟩ := ih (t0 + 1) (pa + (2 * w + 3)) (pc + (2 * w + 3))
      ((decide (a = natBits w t0) || decide (c = natBits w t0)) :: (J ++ S))
      (fun t ht => by
        have e : pa + (2 * w + 3) + t = (pa + t) + (2 * w + 3) := by omega
        rw [e, getD_cons_app_shift _ J S (2 * w + 3) (pa + t) (by omega)]
        exact hpa t ht)
      (fun t ht => by
        have e : pc + (2 * w + 3) + t = (pc + t) + (2 * w + 3) := by omega
        rw [e, getD_cons_app_shift _ J S (2 * w + 3) (pc + t) (by omega)]
        exact hpc t ht)
    refine ⟨T ++ ((decide (a = natBits w t0) || decide (c = natBits w t0)) :: J), ?_, ?_, ?_⟩
    · have e : (cnt + 1) * (2 * w + 3) = cnt * (2 * w + 3) + (2 * w + 3) := Nat.succ_mul cnt _
      rw [List.length_append, hT, List.length_cons, hJ, e]
    · show run (selBit (natBits w t0) pa pc
        ++ dec w cnt (t0 + 1) (pa + (2 * w + 3)) (pc + (2 * w + 3))) S = _
      rw [run_append, hR, hRT]
      simp
    · intro j hj
      cases j with
      | zero =>
        have e : (cnt + 1 - 1 - 0) * (2 * w + 3) = T.length + 0 := by
          rw [hT]; simp
        rw [e, getD_app_right]
        rfl
      | succ j =>
        have hj' : j < cnt := by omega
        have e : cnt + 1 - 1 - (j + 1) = cnt - 1 - j := by omega
        have hlt : (cnt - 1 - j) * (2 * w + 3) < T.length := by
          rw [hT]
          have h1 : (cnt - 1 - j + 1) * (2 * w + 3) ≤ cnt * (2 * w + 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have h1' : (cnt - 1 - j + 1) * (2 * w + 3)
              = (cnt - 1 - j) * (2 * w + 3) + (2 * w + 3) := Nat.succ_mul _ _
          omega
        rw [e, getD_app_left _ _ _ hlt, hget j hj']
        have e2 : t0 + 1 + j = t0 + (j + 1) := by omega
        rw [e2]

theorem decide_natBits (w t : Nat) (a : List Bool) (ha : a.length = w) (ht : t < 2 ^ w) :
    decide (a = natBits w t) = (t == val a) := by
  have hi := eq_natBits_iff w t a ha ht
  by_cases h : a = natBits w t
  · rw [decide_eq_true h, hi.mp h]
    simp
  · have hv : t ≠ val a := fun e => h (hi.mpr e.symm)
    rw [decide_eq_false h]
    exact (beq_eq_false_iff_ne.mpr hv).symm

/-! ### The rearranging circuit -/

/-- Stack positions of the selector bits after the decoder, in the order of the targets. -/
def decOuts (w cnt : Nat) : List Nat := (List.range cnt).map (fun j => (cnt - 1 - j) * (2 * w + 3))

/-- The circuit computing `addrPre w`: the decoder, with outputs `u`, the selector, `L`. -/
def preCircuit (w : Nat) : MCircuit :=
  ⟨dec w (2 ^ w) 0 (2 * w) (3 * w),
   List.range' (2 ^ w * (2 * w + 3)) (2 * w)
     ++ (decOuts w (2 ^ w)
       ++ List.range' (2 ^ w * (2 * w + 3) + 4 * w) (2 * w * 2 ^ w))⟩

theorem preCircuit_computes (w : Nat) (hw : 1 ≤ w) :
    (preCircuit w).Computes (4 * w + 2 * w * 2 ^ w) (addrPre w) := by
  have hG : (dec w (2 ^ w) 0 (2 * w) (3 * w)).length = 2 ^ w * (2 * w + 3) := length_dec ..
  have hpos : 0 < 2 * w * 2 ^ w := Nat.mul_pos (by omega) (Nat.two_pow_pos w)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact WF_dec w _ _ _ _ _ (by omega) (by omega) (by omega)
  · intro p hp
    show p < (dec w (2 ^ w) 0 (2 * w) (3 * w)).length + (4 * w + 2 * w * 2 ^ w)
    rw [hG]
    rcases List.mem_append.mp hp with hp | hp
    · rw [List.mem_range'_1] at hp; omega
    · rcases List.mem_append.mp hp with hp | hp
      · unfold decOuts at hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        rw [List.mem_range] at hj
        have h1 : (2 ^ w - 1 - j + 1) * (2 * w + 3) ≤ 2 ^ w * (2 * w + 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have h1' : (2 ^ w - 1 - j + 1) * (2 * w + 3)
            = (2 ^ w - 1 - j) * (2 * w + 3) + (2 * w + 3) := Nat.succ_mul _ _
        omega
      · rw [List.mem_range'_1] at hp; omega
  · intro s hs
    -- the address blocks of the input
    have hta : ((s.drop (2 * w)).take w).length = w := by
      rw [List.length_take, List.length_drop, hs]; omega
    have htc : ((s.drop (3 * w)).take w).length = w := by
      rw [List.length_take, List.length_drop, hs]; omega
    have hpa : ∀ t, t < w → s.getD (2 * w + t) false = ((s.drop (2 * w)).take w).getD t false := by
      intro t ht
      simp [List.getD_eq_getElem?_getD, ht]
    have hpc : ∀ t, t < w → s.getD (3 * w + t) false = ((s.drop (3 * w)).take w).getD t false := by
      intro t ht
      simp [List.getD_eq_getElem?_getD, ht]
    obtain ⟨T, hT, hRT, hget⟩ := run_dec w (2 ^ w) 0 (2 * w) (3 * w) s
      ((s.drop (2 * w)).take w) ((s.drop (3 * w)).take w) hta htc hpa hpc
    show List.map (fun p => (run (dec w (2 ^ w) 0 (2 * w) (3 * w)) s).getD p false)
        (List.range' (2 ^ w * (2 * w + 3)) (2 * w)
          ++ (decOuts w (2 ^ w)
            ++ List.range' (2 ^ w * (2 * w + 3) + 4 * w) (2 * w * 2 ^ w)))
        = addrPre w s
    rw [hRT, List.map_append, List.map_append]
    unfold addrPre
    -- part 1: the word `u`
    have p1 : List.map (fun p => (T ++ s).getD p false) (List.range' (2 ^ w * (2 * w + 3)) (2 * w))
        = s.take (2 * w) := by
      have hl : (s.take (2 * w)).length = 2 * w := by rw [List.length_take, hs]; omega
      have h := map_getD_range'_mid T (s.take (2 * w)) (s.drop (2 * w))
      rw [List.take_append_drop, hT, hl] at h
      exact h
    -- part 3: the list `L`
    have p3 : List.map (fun p => (T ++ s).getD p false)
          (List.range' (2 ^ w * (2 * w + 3) + 4 * w) (2 * w * 2 ^ w))
        = s.drop (4 * w) := by
      have hl4 : (s.take (4 * w)).length = 4 * w := by rw [List.length_take, hs]; omega
      have hd4 : (s.drop (4 * w)).length = 2 * w * 2 ^ w := by rw [List.length_drop, hs]; omega
      have h := map_getD_range' (T ++ s.take (4 * w)) (s.drop (4 * w))
      rw [List.append_assoc, List.take_append_drop, List.length_append, hT, hl4, hd4] at h
      exact h
    -- part 2: the selector
    have p2 : List.map (fun p => (T ++ s).getD p false) (decOuts w (2 ^ w))
        = addrSel w ((s.drop (2 * w)).take w) ((s.drop (3 * w)).take w) := by
      unfold decOuts addrSel pairSel
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      have hlt : (2 ^ w - 1 - j) * (2 * w + 3) < T.length := by
        rw [hT]
        have h1 : (2 ^ w - 1 - j + 1) * (2 * w + 3) ≤ 2 ^ w * (2 * w + 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have h1' : (2 ^ w - 1 - j + 1) * (2 * w + 3)
            = (2 ^ w - 1 - j) * (2 * w + 3) + (2 * w + 3) := Nat.succ_mul _ _
        omega
      show (T ++ s).getD ((2 ^ w - 1 - j) * (2 * w + 3)) false = _
      rw [getD_app_left _ _ _ hlt, hget j hj, Nat.zero_add]
      show _ = (j == val ((s.drop (2 * w)).take w) || j == val ((s.drop (3 * w)).take w))
      rw [decide_natBits w j _ hta hj, decide_natBits w j _ htc hj]
    rw [p1, p2, p3]

theorem length_decOuts (w cnt : Nat) : (decOuts w cnt).length = cnt := by simp [decOuts]

/-! ### The circuit for the address form -/

/-- The explicit circuit for the address form of the planting map. -/
def plantAddrCircuit (w : Nat) : MCircuit := compC (preCircuit w) (plantCircuit (2 * w) (2 ^ w))

theorem plantAddrCircuit_computes (w : Nat) (hw : 1 ≤ w) :
    (plantAddrCircuit w).Computes (4 * w + 2 * w * 2 ^ w) (plantAddr w) :=
  compC_computes (4 * w + 2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (addrPre w)
    (plant (2 * w) (2 ^ w)) (preCircuit w) (plantCircuit (2 * w) (2 ^ w))
    (preCircuit_computes w hw) (fun s hs => length_addrPre w s hs)
    (plantCircuit_computes (2 * w) (2 ^ w) (two_le_pow w hw))

theorem size_plantAddrCircuit (w : Nat) (hw : 1 ≤ w) :
    (plantAddrCircuit w).size = 8 * (2 * w * 2 ^ w) + 7 * 2 ^ w + 2 * w + 4 := by
  unfold plantAddrCircuit
  rw [size_compC, size_plantCircuit (2 * w) (2 ^ w) (two_le_pow w hw)]
  show (dec w (2 ^ w) 0 (2 * w) (3 * w)).length
      + (List.range' (2 ^ w * (2 * w + 3)) (2 * w)
          ++ (decOuts w (2 ^ w)
            ++ List.range' (2 ^ w * (2 * w + 3) + 4 * w) (2 * w * 2 ^ w))).length
      + (6 * (2 * w * 2 ^ w) + 3 * 2 ^ w + 4) = _
  rw [length_dec, List.length_append, List.length_append, List.length_range', List.length_range',
    length_decOuts]
  have e : 2 ^ w * (2 * w + 3) = 2 * w * 2 ^ w + 3 * 2 ^ w := by
    rw [Nat.mul_add, Nat.mul_comm (2 ^ w) (2 * w), Nat.mul_comm (2 ^ w) 3]
  rw [e]
  omega

end FGOWF
