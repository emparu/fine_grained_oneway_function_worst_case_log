import Proofs.FGOWF.Main

/-!
The address form of the planting map.

Input layout (as a bit string): a word `u` of `2w` bits, two addresses `a` and `c` of `w` bits
each (least significant bit first), and a list `L` of `2^w` words of `2w` bits. Output: `L` with
`u` written into the positions addressed by `a` and `c` (if the two addresses coincide, the
planting map's own rule adds the first two positions).

On uniformly random inputs the output is, except with probability `2^-w`, a uniformly random
list in which one fresh word has been written into two uniformly random distinct positions.
The range is the same as for the selector form: the lists with a repeated word.

This file also restates the reduction of `Main.lean` for an arbitrary map with that range.

The map (`val`, `addrSel`, `addrPre`, `plantAddr`) is defined in `Statements/Maps.lean`.
-/

namespace FGOWF

/-! ### Binary addresses -/

/-- The `w` low bits of `t`, least significant bit first. -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, t => (t % 2 == 1) :: natBits w (t / 2)

theorem length_natBits (w t : Nat) : (natBits w t).length = w := by
  induction w generalizing t with
  | zero => rfl
  | succ w ih => simp [natBits, ih]

theorem val_natBits (w t : Nat) (h : t < 2 ^ w) : val (natBits w t) = t := by
  induction w generalizing t with
  | zero =>
    have : t = 0 := by simpa using h
    subst this; rfl
  | succ w ih =>
    have h2 : t / 2 < 2 ^ w := by rw [Nat.pow_succ] at h; omega
    show (if (t % 2 == 1) = true then 1 else 0) + 2 * val (natBits w (t / 2)) = t
    rw [ih (t / 2) h2]
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem natBits_val (a : List Bool) : natBits a.length (val a) = a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    have hm : ((if b = true then 1 else 0) + 2 * val bs) % 2 = (if b = true then 1 else 0) := by
      cases b <;> simp <;> omega
    have hd : ((if b = true then 1 else 0) + 2 * val bs) / 2 = val bs := by
      cases b <;> simp <;> omega
    show (((if b = true then 1 else 0) + 2 * val bs) % 2 == 1)
        :: natBits bs.length (((if b = true then 1 else 0) + 2 * val bs) / 2) = b :: bs
    rw [hm, hd, ih]
    cases b <;> rfl

/-- A `w`-bit string is the address of `t` exactly when its value is `t`. -/
theorem eq_natBits_iff (w t : Nat) (a : List Bool) (ha : a.length = w) (ht : t < 2 ^ w) :
    a = natBits w t ↔ val a = t := by
  constructor
  · intro h; rw [h]; exact val_natBits w t ht
  · intro h; rw [← h, ← ha]; exact (natBits_val a).symm

/-! ### The map -/

theorem length_addrSel (w : Nat) (a c : List Bool) : (addrSel w a c).length = 2 ^ w := by
  simp [addrSel, pairSel]

theorem length_addrPre (w : Nat) (s : List Bool) (hs : s.length = 4 * w + 2 * w * 2 ^ w) :
    (addrPre w s).length = 2 * w + 2 ^ w + 2 * w * 2 ^ w := by
  unfold addrPre
  rw [List.length_append, List.length_append, length_addrSel, List.length_take,
    List.length_drop, hs]
  omega

theorem two_le_pow (w : Nat) (hw : 1 ≤ w) : 2 ≤ 2 ^ w := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw

theorem length_plantAddr (w : Nat) (hw : 1 ≤ w) (s : List Bool)
    (hs : s.length = 4 * w + 2 * w * 2 ^ w) : (plantAddr w s).length = 2 * w * 2 ^ w :=
  length_plant (2 * w) (2 ^ w) (two_le_pow w hw) _ (length_addrPre w s hs)

/-! ### The range -/

/-- A list with a repeated word is planted by a selector with exactly two positions. -/
theorem plant_surj_pair (k m : Nat) (y : List Bool) (hy : y.length = k * m)
    (h : ¬ (chunks k m y).Nodup) :
    ∃ i j u, i < j ∧ j < m ∧ u.length = k ∧ plant k m (u ++ (pairSel i j m ++ y)) = y := by
  have hlen := length_chunks k m y
  have hex : ∃ i j, ∃ (hi : i < (chunks k m y).length) (hj : j < (chunks k m y).length),
      i < j ∧ (chunks k m y)[i] = (chunks k m y)[j] := by
    apply Classical.byContradiction
    intro hne
    apply h
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij heq
    exact hne ⟨i, j, hi, hj, hij, heq⟩
  obtain ⟨i, j, hi, hj, hij, heq⟩ := hex
  rw [hlen] at hi hj
  have hi2 : i < (chunks k m y).length := by rw [hlen]; exact hi
  have hj2 : j < (chunks k m y).length := by rw [hlen]; exact hj
  have hu : ((chunks k m y)[i]).length = k :=
    length_of_mem_chunks k m y hy _ (List.getElem_mem hi2)
  have hbl : (pairSel i j m).length = m := by simp [pairSel]
  have htwo : two (pairSel i j m) = true := by
    have := count_of_two (pairSel i j m) i j hij
      (by rw [getD_pairSel i j m i hi]; simp)
      (by rw [getD_pairSel i j m j hj]; simp)
    simpa [two] using this
  have hfix : fix (pairSel i j m) = pairSel i j m := by
    unfold fix; rw [htwo]; rfl
  have hov : overwrite k (chunks k m y)[i] (pairSel i j m) y = y := by
    apply overwrite_self
    · rw [hbl]; exact hy
    · intro t ht htt
      rw [hbl] at ht ⊢
      rw [getD_pairSel i j m t ht] at htt
      have ht2 : t < (chunks k m y).length := by rw [hlen]; exact ht
      rw [getD_eq_getElem' _ _ _ ht2]
      have : t = i ∨ t = j := by simpa using htt
      rcases this with rfl | rfl
      · rfl
      · exact heq.symm
  refine ⟨i, j, (chunks k m y)[i], hij, hj, hu, ?_⟩
  unfold plant
  have e1 : ((chunks k m y)[i] ++ (pairSel i j m ++ y)).take k = (chunks k m y)[i] :=
    List.take_left' hu
  have e2 : ((chunks k m y)[i] ++ (pairSel i j m ++ y)).drop k = pairSel i j m ++ y :=
    List.drop_left' hu
  have e3 : (pairSel i j m ++ y).take m = pairSel i j m := List.take_left' hbl
  have e4 : ((chunks k m y)[i] ++ (pairSel i j m ++ y)).drop (k + m) = y := by
    rw [← List.append_assoc]
    exact List.drop_left' (by simp [hu, hbl])
  rw [e1, e2, e3, e4, hfix, hov]

/-- Every output of the address form has a repeated word. -/
theorem plantAddr_not_nodup (w : Nat) (hw : 1 ≤ w) (s : List Bool)
    (hs : s.length = 4 * w + 2 * w * 2 ^ w) :
    ¬ (chunks (2 * w) (2 ^ w) (plantAddr w s)).Nodup :=
  plant_not_nodup (2 * w) (2 ^ w) (two_le_pow w hw) _ (length_addrPre w s hs)

/-- Every list with a repeated word is an output of the address form. -/
theorem plantAddr_surj (w : Nat) (y : List Bool) (hy : y.length = 2 * w * 2 ^ w)
    (h : ¬ (chunks (2 * w) (2 ^ w) y).Nodup) :
    ∃ s, s.length = 4 * w + 2 * w * 2 ^ w ∧ plantAddr w s = y := by
  obtain ⟨i, j, u, hij, hj, hu, hp⟩ := plant_surj_pair (2 * w) (2 ^ w) y hy h
  have hA : (natBits w i).length = w := length_natBits w i
  have hC : (natBits w j).length = w := length_natBits w j
  refine ⟨u ++ (natBits w i ++ (natBits w j ++ y)), ?_, ?_⟩
  · simp only [List.length_append, hu, hA, hC, hy]
    omega
  · have e1 : (u ++ (natBits w i ++ (natBits w j ++ y))).take (2 * w) = u := List.take_left' hu
    have e2 : (u ++ (natBits w i ++ (natBits w j ++ y))).drop (2 * w)
        = natBits w i ++ (natBits w j ++ y) := List.drop_left' hu
    have e3 : (natBits w i ++ (natBits w j ++ y)).take w = natBits w i := List.take_left' hA
    have e4 : (u ++ (natBits w i ++ (natBits w j ++ y))).drop (3 * w) = natBits w j ++ y := by
      rw [← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, hu, hA]; omega)
    have e5 : (natBits w j ++ y).take w = natBits w j := List.take_left' hC
    have e6 : (u ++ (natBits w i ++ (natBits w j ++ y))).drop (4 * w) = y := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, List.length_append, hu, hA, hC]; omega)
    unfold plantAddr addrPre
    rw [e1, e2, e3, e4, e5, e6]
    unfold addrSel
    rw [val_natBits w i (by omega), val_natBits w j hj]
    exact hp

/-- **Range of the address form**: exactly the lists with a repeated word. -/
theorem range_plantAddr (w : Nat) (hw : 1 ≤ w) (y : List Bool) (hy : y.length = 2 * w * 2 ^ w) :
    (∃ s, s.length = 4 * w + 2 * w * 2 ^ w ∧ plantAddr w s = y)
      ↔ ¬ (chunks (2 * w) (2 ^ w) y).Nodup := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact plantAddr_not_nodup w hw s hs
  · exact plantAddr_surj w y hy

/-! ### The reduction for any map with this range -/

/-- The decider of `Main.lean`, for any map `f : {0,1}^N → {0,1}^{k m}` whose range is the set
of lists with a repeated word: an inverter `G` and a circuit `F` for `f` give a program for
list distinctness with `size G + size F + N + 4 k m + 2` gates. -/
theorem decider_of_inverter_range (k m N : Nat) (hk : 0 < k) (hm : 2 ≤ m)
    (f : List Bool → List Bool)
    (hlen : ∀ x, x.length = N → (f x).length = k * m)
    (hrange : ∀ y, y.length = k * m →
      ((∃ x, x.length = N ∧ f x = y) ↔ ¬ (chunks k m y).Nodup))
    (F G : MCircuit) (hF : F.Computes N f) (hG : G.Inverts (k * m) N f) :
    ∃ ds : List Gate, WF ds (k * m) ∧
      (∀ y, y.length = k * m → output ds y = decide ((chunks k m y).Nodup)) ∧
      ds.length = G.size + F.size + N + 4 * (k * m) + 2 := by
  have hn : 0 < k * m := Nat.mul_pos hk (by omega)
  obtain ⟨hwf, hlen', hcorr⟩ := range_decider (k * m) N f hlen hn F G hF hG
  refine ⟨deciderGates (k * m) N F G ++ [notGate], ?_, ?_, ?_⟩
  · rw [WF_append]
    exact ⟨hwf, by show 0 < _; omega, by show 0 < _; omega, trivial⟩
  · intro y hy
    rw [output_append_not]
    have h1 := hcorr y hy
    have h2 := hrange y hy
    by_cases hnd : (chunks k m y).Nodup
    · have : ¬ (output (deciderGates (k * m) N F G) y = true) := by
        intro ho
        exact (h2.mp (h1.mp ho)) hnd
      simp [hnd, this]
    · have : output (deciderGates (k * m) N F G) y = true :=
        h1.mpr (h2.mpr hnd)
      simp [hnd, this]
  · rw [List.length_append, hlen']
    rfl

/-- Lower bound for inverters of any map with this range. -/
theorem inverter_lower_bound_range (k m N B : Nat) (hk : 0 < k) (hm : 2 ≤ m)
    (H : DistinctnessNeeds k m B)
    (f : List Bool → List Bool)
    (hlen : ∀ x, x.length = N → (f x).length = k * m)
    (hrange : ∀ y, y.length = k * m →
      ((∃ x, x.length = N ∧ f x = y) ↔ ¬ (chunks k m y).Nodup))
    (F G : MCircuit) (hF : F.Computes N f) (hG : G.Inverts (k * m) N f) :
    B ≤ G.size + F.size + N + 4 * (k * m) + 2 := by
  obtain ⟨ds, hwf, hcorr, hl⟩ := decider_of_inverter_range k m N hk hm f hlen hrange F G hF hG
  have := H ds hwf hcorr
  omega

/-- The decider for the address form. -/
theorem decider_of_inverter_addr (w : Nat) (hw : 1 ≤ w) (F G : MCircuit)
    (hF : F.Computes (4 * w + 2 * w * 2 ^ w) (plantAddr w))
    (hG : G.Inverts (2 * w * 2 ^ w) (4 * w + 2 * w * 2 ^ w) (plantAddr w)) :
    ∃ ds : List Gate, WF ds (2 * w * 2 ^ w) ∧
      (∀ y, y.length = 2 * w * 2 ^ w →
        output ds y = decide ((chunks (2 * w) (2 ^ w) y).Nodup)) ∧
      ds.length = G.size + F.size + (4 * w + 2 * w * 2 ^ w) + 4 * (2 * w * 2 ^ w) + 2 :=
  decider_of_inverter_range (2 * w) (2 ^ w) (4 * w + 2 * w * 2 ^ w) (by omega) (two_le_pow w hw)
    (plantAddr w) (fun x hx => length_plantAddr w hw x hx) (fun y hy => range_plantAddr w hw y hy)
    F G hF hG

end FGOWF
