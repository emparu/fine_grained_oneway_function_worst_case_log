import Proofs.FGOWF.ForwardLemmas

/-!
An explicit circuit for the planting map with `6·k·m + 3·m + 4` gates.

Stages: two constants, the scan (is the selector already selecting two positions?), two gates
that force the first two selector bits if it is not, one `fetch` that lays out the list, the
repeated word and the repeated selector as three blocks, and three position-wise layers
`((L ≠ U) ∧ B) ≠ L`.
-/

namespace FGOWF

def constF : Gate := ⟨fun _ _ => false, 0, 0⟩
def orNot (i j : Nat) : Gate := ⟨fun x y => x || !y, i, j⟩

def selL (k m : Nat) : List Nat := List.range' (3 * m + 4 + k + m) (k * m)
def selU (k m : Nat) : List Nat := (List.replicate m (List.range' (3 * m + 4) k)).flatten
def selB (k m : Nat) : List Nat :=
  List.replicate k 1 ++ List.replicate k 0
    ++ ((List.range' (3 * m + 4 + k + 2) (m - 2)).map (fun p => List.replicate k p)).flatten

def plantGates (k m : Nat) : List Gate :=
  [constF, constF] ++ scanProg (k + 2) m
    ++ [orNot (3 * m + 2 + k) 1, orNot (3 * m + 2 + 1 + k + 1) 2]
    ++ fetch (selL k m ++ selU k m ++ selB k m)
    ++ zipAt (fun x y => x != y) 0 (k * m) (k * m)
    ++ zipAt (fun x y => x && y) 0 (3 * (k * m)) (k * m)
    ++ zipAt (fun x y => x != y) 0 (2 * (k * m)) (k * m)

/-- The forward circuit: outputs are the top `k·m` stack positions. -/
def plantCircuit (k m : Nat) : MCircuit := ⟨plantGates k m, List.range' 0 (k * m)⟩

/-! ### Sizes -/

theorem length_flatten_replicate {α : Type} (m : Nat) (blk : List α) :
    (List.replicate m blk).flatten.length = m * blk.length := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem length_flatten_map_replicate (l : List Nat) (k : Nat) :
    ((l.map (fun p => List.replicate k p)).flatten).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Nat.succ_mul]; omega

theorem length_sel (k m : Nat) (hm : 2 ≤ m) :
    (selL k m ++ selU k m ++ selB k m).length = 3 * (k * m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  simp only [selL, selU, selB, List.length_append, List.length_range', length_flatten_replicate,
    length_flatten_map_replicate, List.length_replicate, Nat.add_sub_cancel]
  have e1 : (m' + 2) * k = k * (m' + 2) := Nat.mul_comm _ _
  have e2 : k * (m' + 2) = k * m' + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
  have e3 : m' * k = k * m' := Nat.mul_comm _ _
  omega

theorem size_plantCircuit (k m : Nat) (hm : 2 ≤ m) :
    (plantCircuit k m).size = 6 * (k * m) + 3 * m + 4 := by
  simp only [MCircuit.size, plantCircuit, plantGates, List.length_append, length_fetch,
    length_sel k m hm, length_zipAt, length_scanProg, List.length_cons, List.length_nil]
  omega

/-! ### Correctness -/

theorem getD_cons1 (a : Bool) (S : List Bool) (i : Nat) :
    (a :: S).getD (i + 1) false = S.getD i false := by simp

theorem getD_cons2 (a b : Bool) (S : List Bool) (i : Nat) :
    (a :: b :: S).getD (i + 2) false = S.getD i false := by simp

theorem map_flatten_replicate (f : Nat → Bool) (m : Nat) (blk : List Nat) :
    (List.replicate m blk).flatten.map f = (List.replicate m (blk.map f)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

theorem map_flatten_map_replicate (f : Nat → Bool) (k : Nat) (l : List Nat) :
    ((l.map (fun p => List.replicate k p)).flatten).map f
      = ((l.map f).map (fun c => List.replicate k c)).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem eval_plantCircuit_aux (k m : Nat) (hm : 2 ≤ m) (u b L : List Bool)
    (hu : u.length = k) (hb : b.length = m) (hL : L.length = k * m) :
    (plantCircuit k m).eval (u ++ (b ++ L)) = overwrite k u (fix b) L := by
  -- phase A: two constants
  have hA : run [constF, constF] (u ++ (b ++ L)) = false :: false :: (u ++ (b ++ L)) := rfl
  -- phase B: the scan
  obtain ⟨TB, hTB, hSB⟩ := run_split (scanProg (k + 2) m) (false :: false :: (u ++ (b ++ L)))
  rw [length_scanProg] at hTB
  have hbq : ∀ t, t < m → (u ++ (b ++ L)).getD (k + t) false = b.getD t false := by
    intro t ht
    have h := getD_block u b L t (by rw [hb]; exact ht)
    rw [hu] at h; exact h
  have hc : (TB ++ false :: false :: (u ++ (b ++ L))).getD 1 false = two b := by
    rw [← hSB, run_scanProg m (k + 2) false false (u ++ (b ++ L)) b (by omega) hb, scan2_two]
    intro t ht
    have e : k + 2 + t = (k + t) + 2 := by omega
    rw [e, getD_cons2]
    exact hbq t ht
  have hidx : ∀ q, (TB ++ false :: false :: (u ++ (b ++ L))).getD (3 * m + 2 + q) false
      = (u ++ (b ++ L)).getD q false := by
    intro q
    have h := getD_app_right TB (false :: false :: (u ++ (b ++ L))) (q + 2)
    rw [hTB] at h
    have e : 3 * m + 2 + q = 3 * m + (q + 2) := by omega
    rw [e, h, getD_cons2]
  -- phase C: force the first two selector bits
  have e0 : (TB ++ false :: false :: (u ++ (b ++ L))).getD (3 * m + 2 + k) false
      = b.getD 0 false := by
    rw [hidx k]; exact hbq 0 (by omega)
  have e1 : ((b.getD 0 false || !two b) :: (TB ++ false :: false :: (u ++ (b ++ L)))).getD
      (3 * m + 2 + 1 + k + 1) false = b.getD 1 false := by
    rw [getD_cons1]
    have e : 3 * m + 2 + 1 + k = 3 * m + 2 + (k + 1) := by omega
    rw [e, hidx (k + 1)]; exact hbq 1 (by omega)
  have e2 : ((b.getD 0 false || !two b) :: (TB ++ false :: false :: (u ++ (b ++ L)))).getD
      2 false = two b := by
    rw [show ((b.getD 0 false || !two b) :: (TB ++ false :: false :: (u ++ (b ++ L)))).getD 2 false
        = (TB ++ false :: false :: (u ++ (b ++ L))).getD 1 false from getD_cons1 _ _ 1]
    exact hc
  have hC : run [orNot (3 * m + 2 + k) 1, orNot (3 * m + 2 + 1 + k + 1) 2]
        (TB ++ false :: false :: (u ++ (b ++ L)))
      = (b.getD 1 false || !two b) :: (b.getD 0 false || !two b)
          :: (TB ++ false :: false :: (u ++ (b ++ L))) := by
    simp only [run, orNot]
    rw [e0, hc, e1, e2]
  -- name the stack after phase C
  obtain ⟨S, hS⟩ : ∃ S : List Bool, S = (b.getD 1 false || !two b) :: (b.getD 0 false || !two b)
      :: (TB ++ false :: false :: (u ++ (b ++ L))) := ⟨_, rfl⟩
  rw [← hS] at hC
  have hS0 : S.getD 0 false = (b.getD 1 false || !two b) := by rw [hS]; rfl
  have hS1 : S.getD 1 false = (b.getD 0 false || !two b) := by rw [hS]; rfl
  obtain ⟨pre0, hpre0⟩ : ∃ pre0 : List Bool, pre0 = (b.getD 1 false || !two b)
      :: (b.getD 0 false || !two b) :: (TB ++ [false, false]) := ⟨_, rfl⟩
  have hpre0l : pre0.length = 3 * m + 4 := by rw [hpre0]; simp [hTB]
  have hSpre : S = pre0 ++ (u ++ (b ++ L)) := by rw [hS, hpre0]; simp
  -- phase D: the three blocks
  have mapL : (selL k m).map (fun p => S.getD p false) = L := by
    have hS' : S = (pre0 ++ u ++ b) ++ L := by rw [hSpre]; simp
    have hl : (pre0 ++ u ++ b).length = 3 * m + 4 + k + m := by
      simp only [List.length_append, hpre0l, hu, hb]
    have h := map_getD_range' (pre0 ++ u ++ b) L
    rw [hl, hL, ← hS'] at h
    exact h
  have mapU0 : (List.range' (3 * m + 4) k).map (fun p => S.getD p false) = u := by
    have h := map_getD_range'_mid pre0 u (b ++ L)
    rw [hpre0l, hu, ← hSpre] at h
    exact h
  have mapU : (selU k m).map (fun p => S.getD p false) = (List.replicate m u).flatten := by
    unfold selU
    rw [map_flatten_replicate, mapU0]
  have hb2 : b = b.take 2 ++ b.drop 2 := (List.take_append_drop 2 b).symm
  have mapB0 : (List.range' (3 * m + 4 + k + 2) (m - 2)).map (fun p => S.getD p false)
      = b.drop 2 := by
    have hS' : S = (pre0 ++ u ++ b.take 2) ++ (b.drop 2 ++ L) := by
      rw [hSpre]
      have e : b.take 2 ++ (b.drop 2 ++ L) = b ++ L := by
        rw [← List.append_assoc, List.take_append_drop]
      simp only [List.append_assoc, e]
    have hl : (pre0 ++ u ++ b.take 2).length = 3 * m + 4 + k + 2 := by
      simp only [List.length_append, hpre0l, hu, List.length_take, hb]
      omega
    have hl2 : (b.drop 2).length = m - 2 := by rw [List.length_drop, hb]
    have h := map_getD_range'_mid (pre0 ++ u ++ b.take 2) (b.drop 2) L
    rw [hl, hl2, ← hS'] at h
    exact h
  have mapB : (selB k m).map (fun p => S.getD p false)
      = ((fix b).map (fun c => List.replicate k c)).flatten := by
    unfold selB
    rw [List.map_append, List.map_append, List.map_replicate, List.map_replicate,
      map_flatten_map_replicate, mapB0, hS0, hS1, fix_eq b (by omega)]
    simp
  have hD : run (fetch (selL k m ++ selU k m ++ selB k m)) S
      = L ++ ((List.replicate m u).flatten
          ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S)) := by
    rw [run_fetch, List.map_append, List.map_append, mapL, mapU, mapB]
    simp
  -- lengths of the blocks
  have hUl : (List.replicate m u).flatten.length = k * m := by
    rw [length_flatten_replicate, hu, Nat.mul_comm]
  have hfb : (fix b).length = m := by rw [length_fix b (by omega), hb]
  have hBl : (((fix b).map (fun c => List.replicate k c)).flatten).length = k * m := by
    have h := length_flatten_map_replicate ((fix b).map (fun c => if c then 1 else 0)) k
    have e : (((fix b).map (fun c => List.replicate k c)).flatten).length = (fix b).length * k := by
      clear h
      induction (fix b) with
      | nil => simp
      | cons a as ih => simp [ih, Nat.succ_mul]; omega
    rw [e, hfb, Nat.mul_comm]
  -- phase E: X = L ≠ U
  have hE : run (zipAt (fun x y => x != y) 0 (k * m) (k * m))
        (L ++ ((List.replicate m u).flatten
          ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S)))
      = List.zipWith (fun x y => x != y) L (List.replicate m u).flatten
          ++ (L ++ ((List.replicate m u).flatten
            ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S))) := by
    apply run_zipAt _ (k * m) 0 (k * m) _ L (List.replicate m u).flatten hL hUl
    · intro t ht
      rw [Nat.zero_add]
      exact getD_app_left _ _ t (by rw [hL]; exact ht)
    · intro t ht
      have h := getD_block L (List.replicate m u).flatten
        (((fix b).map (fun c => List.replicate k c)).flatten ++ S) t (by rw [hUl]; exact ht)
      rw [hL] at h
      exact h
  have hXl : (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten).length = k * m := by
    simp [hL, hUl]
  -- phase F: Y = X ∧ B
  have hF : run (zipAt (fun x y => x && y) 0 (3 * (k * m)) (k * m))
        (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten
          ++ (L ++ ((List.replicate m u).flatten
            ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S))))
      = List.zipWith (fun x y => x && y)
            (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
            ((fix b).map (fun c => List.replicate k c)).flatten
          ++ (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten
            ++ (L ++ ((List.replicate m u).flatten
              ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S)))) := by
    apply run_zipAt _ (k * m) 0 (3 * (k * m)) _ _ _ hXl hBl
    · intro t ht
      rw [Nat.zero_add]
      exact getD_app_left _ _ t (by rw [hXl]; exact ht)
    · intro t ht
      have h := getD_block
        (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten ++ L
          ++ (List.replicate m u).flatten)
        (((fix b).map (fun c => List.replicate k c)).flatten) S t (by rw [hBl]; exact ht)
      have hl : (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten ++ L
          ++ (List.replicate m u).flatten).length = 3 * (k * m) := by
        simp only [List.length_append, hXl, hL, hUl]; omega
      rw [hl] at h
      rw [← h]
      simp
  have hYl : (List.zipWith (fun x y => x && y)
      (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
      ((fix b).map (fun c => List.replicate k c)).flatten).length = k * m := by
    simp [hL, hUl, hBl]
  -- phase G: OUT = Y ≠ L
  have hG : run (zipAt (fun x y => x != y) 0 (2 * (k * m)) (k * m))
        (List.zipWith (fun x y => x && y)
            (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
            ((fix b).map (fun c => List.replicate k c)).flatten
          ++ (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten
            ++ (L ++ ((List.replicate m u).flatten
              ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S)))))
      = List.zipWith (fun x y => x != y)
            (List.zipWith (fun x y => x && y)
              (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
              ((fix b).map (fun c => List.replicate k c)).flatten) L
          ++ (List.zipWith (fun x y => x && y)
              (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
              ((fix b).map (fun c => List.replicate k c)).flatten
            ++ (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten
              ++ (L ++ ((List.replicate m u).flatten
                ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S))))) := by
    apply run_zipAt _ (k * m) 0 (2 * (k * m)) _ _ L hYl hL
    · intro t ht
      rw [Nat.zero_add]
      exact getD_app_left _ _ t (by rw [hYl]; exact ht)
    · intro t ht
      have h := getD_block
        (List.zipWith (fun x y => x && y)
            (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
            ((fix b).map (fun c => List.replicate k c)).flatten
          ++ List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
        L ((List.replicate m u).flatten
          ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S)) t (by rw [hL]; exact ht)
      have hl : (List.zipWith (fun x y => x && y)
            (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
            ((fix b).map (fun c => List.replicate k c)).flatten
          ++ List.zipWith (fun x y => x != y) L (List.replicate m u).flatten).length
          = 2 * (k * m) := by
        simp only [List.length_append, hYl, hXl]; omega
      rw [hl] at h
      rw [← h]
      simp
  -- assemble
  have hmux := mux_overwrite k u hu (fix b) L (by rw [hfb]; exact hL)
  rw [hfb] at hmux
  have hrun : run (plantGates k m) (u ++ (b ++ L))
      = overwrite k u (fix b) L
          ++ (List.zipWith (fun x y => x && y)
              (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
              ((fix b).map (fun c => List.replicate k c)).flatten
            ++ (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten
              ++ (L ++ ((List.replicate m u).flatten
                ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S))))) := by
    unfold plantGates
    rw [run_append, run_append, run_append, run_append, run_append, run_append,
      hA, hSB, hC, hD, hE, hF, hG, hmux]
  have hOl : (overwrite k u (fix b) L).length = k * m := by
    rw [length_overwrite k u (fix b) L hu (by rw [hfb]; exact hL), hfb]
  show List.map (fun p => (run (plantGates k m) (u ++ (b ++ L))).getD p false)
      (List.range' 0 (k * m)) = _
  rw [hrun]
  have h := map_getD_range'_mid [] (overwrite k u (fix b) L)
    (List.zipWith (fun x y => x && y)
        (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten)
        ((fix b).map (fun c => List.replicate k c)).flatten
      ++ (List.zipWith (fun x y => x != y) L (List.replicate m u).flatten
        ++ (L ++ ((List.replicate m u).flatten
          ++ (((fix b).map (fun c => List.replicate k c)).flatten ++ S)))))
  rw [hOl] at h
  exact h

end FGOWF
