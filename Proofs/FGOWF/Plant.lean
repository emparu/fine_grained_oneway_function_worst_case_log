import Proofs.FGOWF.Reduction
import Statements.Maps

/-!
The collision-planting map and its range.

Input layout (as a bit string): a word `u` of `k` bits, a selector `b` of `m` bits and a
list `L` of `m` words of `k` bits. Output: `L` with the word `u` written into every
selected position, where the selector is first forced to select at least two positions.
The range is exactly the set of lists in which some word occurs twice.

The map (`chunks`, `two`, `fix`, `overwrite`, `plant`, `pairSel`) is defined in
`Statements/Maps.lean`; this file proves its properties.
-/

namespace FGOWF

/-! ### Lengths -/

theorem length_chunks (k m : Nat) (s : List Bool) : (chunks k m s).length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [chunks, ih]

theorem length_fix (b : List Bool) (hb : 2 ≤ b.length) : (fix b).length = b.length := by
  unfold fix
  split
  · rfl
  · simp; omega

theorem length_overwrite (k : Nat) (u b L : List Bool) (hu : u.length = k)
    (hL : L.length = k * b.length) : (overwrite k u b L).length = k * b.length := by
  induction b generalizing L with
  | nil => rfl
  | cons c cs ih =>
    have hL' : L.length = k * cs.length + k := by rw [hL, List.length_cons, Nat.mul_succ]
    have hd : (L.drop k).length = k * cs.length := by rw [List.length_drop, hL']; omega
    have ht : (L.take k).length = k := by rw [List.length_take, hL']; omega
    show ((if c = true then u else L.take k) ++ overwrite k u cs (L.drop k)).length = _
    rw [List.length_append, ih _ hd, List.length_cons, Nat.mul_succ]
    split <;> omega

theorem length_plant (k m : Nat) (hm : 2 ≤ m) (s : List Bool) (hs : s.length = k + m + k * m) :
    (plant k m s).length = k * m := by
  have hb : ((s.drop k).take m).length = m := by
    rw [List.length_take, List.length_drop, hs]; omega
  have hfb : (fix ((s.drop k).take m)).length = m := by
    rw [length_fix _ (by omega), hb]
  have h := length_overwrite k (s.take k) (fix ((s.drop k).take m)) (s.drop (k + m))
    (by rw [List.length_take, hs]; omega) (by rw [List.length_drop, hs, hfb]; omega)
  rw [hfb] at h
  exact h

/-! ### Selectors with two selected positions -/

theorem exists_true_of_count_pos (b : List Bool) (h : 0 < b.count true) :
    ∃ j, j < b.length ∧ b.getD j false = true := by
  induction b with
  | nil => simp at h
  | cons c cs ih =>
    cases c with
    | true => exact ⟨0, by simp, rfl⟩
    | false =>
      have h' : 0 < cs.count true := by simpa using h
      obtain ⟨j, hj, hjt⟩ := ih h'
      exact ⟨j + 1, by simp; omega, by simpa using hjt⟩

theorem exists_two_of_count (b : List Bool) (h : 2 ≤ b.count true) :
    ∃ i j, i < j ∧ j < b.length ∧ b.getD i false = true ∧ b.getD j false = true := by
  induction b with
  | nil => simp at h
  | cons c cs ih =>
    cases c with
    | true =>
      have h' : 0 < cs.count true := by
        have : (true :: cs).count true = cs.count true + 1 := by simp
        omega
      obtain ⟨j, hj, hjt⟩ := exists_true_of_count_pos cs h'
      exact ⟨0, j + 1, by omega, by simp; omega, rfl, by simpa using hjt⟩
    | false =>
      have h' : 2 ≤ cs.count true := by simpa using h
      obtain ⟨i, j, hij, hj, hit, hjt⟩ := ih h'
      exact ⟨i + 1, j + 1, by omega, by simp; omega, by simpa using hit, by simpa using hjt⟩

theorem count_pos_of_true (b : List Bool) (j : Nat) (hj : b.getD j false = true) :
    0 < b.count true := by
  induction b generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero =>
      have : c = true := by simpa using hj
      subst this; simp
    | succ j =>
      have h := ih j (by simpa using hj)
      have : cs.count true ≤ (c :: cs).count true := by
        cases c <;> simp
      omega

theorem count_of_two (b : List Bool) (i j : Nat) (hij : i < j)
    (hi : b.getD i false = true) (hj : b.getD j false = true) : 2 ≤ b.count true := by
  induction b generalizing i j with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero =>
      have hc : c = true := by simpa using hi
      subst hc
      cases j with
      | zero => omega
      | succ j =>
        have := count_pos_of_true cs j (by simpa using hj)
        have e : (true :: cs).count true = cs.count true + 1 := by simp
        omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have h := ih i j (by omega) (by simpa using hi) (by simpa using hj)
        have : cs.count true ≤ (c :: cs).count true := by
          cases c <;> simp
        omega

theorem fix_has_two (b : List Bool) :
    ∃ i j, i < j ∧ j < (fix b).length ∧ (fix b).getD i false = true ∧ (fix b).getD j false = true := by
  unfold fix
  split
  · rename_i h
    exact exists_two_of_count b (by simpa [two] using h)
  · exact ⟨0, 1, by omega, by simp, rfl, rfl⟩

/-! ### The words of a planted list -/

theorem chunks_overwrite (k : Nat) (u b L : List Bool) (hu : u.length = k)
    (hL : L.length = k * b.length) :
    chunks k b.length (overwrite k u b L)
      = List.zipWith (fun c w => if c = true then u else w) b (chunks k b.length L) := by
  induction b generalizing L with
  | nil => rfl
  | cons c cs ih =>
    have hL' : L.length = k * cs.length + k := by rw [hL, List.length_cons, Nat.mul_succ]
    have hd : (L.drop k).length = k * cs.length := by rw [List.length_drop, hL']; omega
    have ht : (L.take k).length = k := by rw [List.length_take, hL']; omega
    have hW : (if c = true then u else L.take k).length = k := by split <;> assumption
    show chunks k (cs.length + 1)
        ((if c = true then u else L.take k) ++ overwrite k u cs (L.drop k)) = _
    show ((if c = true then u else L.take k) ++ overwrite k u cs (L.drop k)).take k
        :: chunks k cs.length
            (((if c = true then u else L.take k) ++ overwrite k u cs (L.drop k)).drop k) = _
    rw [List.take_left' hW, List.drop_left' hW, ih _ hd]
    rfl

theorem length_of_mem_chunks (k m : Nat) (y : List Bool) (hy : y.length = k * m) :
    ∀ w ∈ chunks k m y, w.length = k := by
  induction m generalizing y with
  | zero => intro w hw; simp [chunks] at hw
  | succ m ih =>
    have hy' : y.length = k * m + k := by rw [hy, Nat.mul_succ]
    intro w hw
    simp only [chunks, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [List.length_take, hy']; omega
    · exact ih (y.drop k) (by rw [List.length_drop, hy']; omega) w hw

theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) (i : Nat) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Every planted list has a repeated word. -/
theorem plant_not_nodup (k m : Nat) (hm : 2 ≤ m) (s : List Bool)
    (hs : s.length = k + m + k * m) : ¬ (chunks k m (plant k m s)).Nodup := by
  have hb : ((s.drop k).take m).length = m := by
    rw [List.length_take, List.length_drop, hs]; omega
  have hfb : (fix ((s.drop k).take m)).length = m := by
    rw [length_fix _ (by omega), hb]
  have hu : (s.take k).length = k := by rw [List.length_take, hs]; omega
  have hL : (s.drop (k + m)).length = k * (fix ((s.drop k).take m)).length := by
    rw [List.length_drop, hs, hfb]; omega
  have hc := chunks_overwrite k (s.take k) (fix ((s.drop k).take m)) (s.drop (k + m)) hu hL
  rw [hfb] at hc
  obtain ⟨i, j, hij, hj, hit, hjt⟩ := fix_has_two ((s.drop k).take m)
  rw [hfb] at hj
  intro hnd
  unfold plant at hnd
  rw [hc] at hnd
  have hZ : (List.zipWith (fun c w => if c = true then s.take k else w)
      (fix ((s.drop k).take m)) (chunks k m (s.drop (k + m)))).length = m := by
    simp [hfb, length_chunks]
  have hpw := (List.pairwise_iff_getElem.mp hnd) i j (by rw [hZ]; omega) (by rw [hZ]; exact hj) hij
  apply hpw
  have hi' : i < (fix ((s.drop k).take m)).length := by rw [hfb]; omega
  have hj' : j < (fix ((s.drop k).take m)).length := by rw [hfb]; exact hj
  rw [getD_eq_getElem' _ _ _ hi'] at hit
  rw [getD_eq_getElem' _ _ _ hj'] at hjt
  simp [List.getElem_zipWith, hit, hjt]

/-- Writing `u` into positions that already hold `u` changes nothing. -/
theorem overwrite_self (k : Nat) (u : List Bool) (b y : List Bool)
    (hy : y.length = k * b.length)
    (h : ∀ t, t < b.length → b.getD t false = true → (chunks k b.length y).getD t [] = u) :
    overwrite k u b y = y := by
  induction b generalizing y with
  | nil =>
    have : y = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa using hy
    subst this; rfl
  | cons c cs ih =>
    have hy' : y.length = k * cs.length + k := by rw [hy, List.length_cons, Nat.mul_succ]
    have hd : (y.drop k).length = k * cs.length := by rw [List.length_drop, hy']; omega
    have h0 : c = true → y.take k = u := by
      intro hc
      have := h 0 (by simp) (by simpa using hc)
      simpa [chunks] using this
    have hrec : overwrite k u cs (y.drop k) = y.drop k := by
      apply ih _ hd
      intro t ht htt
      have := h (t + 1) (by simp; omega) (by simpa using htt)
      simpa [chunks] using this
    show (if c = true then u else y.take k) ++ overwrite k u cs (y.drop k) = y
    rw [hrec]
    have : (if c = true then u else y.take k) = y.take k := by
      split
      · rename_i hc; exact (h0 hc).symm
      · rfl
    rw [this, List.take_append_drop]

theorem getD_pairSel (i j m t : Nat) (ht : t < m) :
    (pairSel i j m).getD t false = (t == i || t == j) := by
  simp [pairSel, List.getD_eq_getElem?_getD, ht]

/-- Every list with a repeated word is planted. -/
theorem plant_surj (k m : Nat) (y : List Bool) (hy : y.length = k * m)
    (h : ¬ (chunks k m y).Nodup) : ∃ s, s.length = k + m + k * m ∧ plant k m s = y := by
  have hlen := length_chunks k m y
  -- two equal words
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
  refine ⟨(chunks k m y)[i] ++ (pairSel i j m ++ y), ?_, ?_⟩
  · simp only [List.length_append, hu, hbl, hy]
    omega
  · unfold plant
    have e1 : ((chunks k m y)[i] ++ (pairSel i j m ++ y)).take k = (chunks k m y)[i] :=
      List.take_left' hu
    have e2 : ((chunks k m y)[i] ++ (pairSel i j m ++ y)).drop k = pairSel i j m ++ y :=
      List.drop_left' hu
    have e3 : (pairSel i j m ++ y).take m = pairSel i j m := List.take_left' hbl
    have e4 : ((chunks k m y)[i] ++ (pairSel i j m ++ y)).drop (k + m) = y := by
      rw [← List.append_assoc]
      exact List.drop_left' (by simp [hu, hbl])
    rw [e1, e2, e3, e4, hfix, hov]

/-- **Range of the planting map**: exactly the lists with a repeated word. -/
theorem range_plant (k m : Nat) (hm : 2 ≤ m) (y : List Bool) (hy : y.length = k * m) :
    (∃ s, s.length = k + m + k * m ∧ plant k m s = y) ↔ ¬ (chunks k m y).Nodup := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact plant_not_nodup k m hm s hs
  · exact plant_surj k m y hy

end FGOWF
