import Proofs.FGOWF.Scan

/-!
List lemmas used to verify the forward circuit of the planting map.
-/

namespace FGOWF

theorem getD_block (pre blk post : List Bool) (t : Nat) (ht : t < blk.length) :
    (pre ++ (blk ++ post)).getD (pre.length + t) false = blk.getD t false := by
  rw [getD_app_right]
  exact getD_app_left _ _ t ht

theorem map_getD_range'_mid (pre y post : List Bool) :
    (List.range' pre.length y.length).map (fun p => (pre ++ (y ++ post)).getD p false) = y := by
  induction y generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    have h0 : (pre ++ (v :: vs ++ post)).getD pre.length false = v := by
      have h := getD_app_right pre (v :: vs ++ post) 0
      rw [Nat.add_zero] at h
      rw [h]
      rfl
    have h1 := ih (pre ++ [v])
    have e : (pre ++ [v]).length = pre.length + 1 := by simp
    rw [e] at h1
    have e2 : pre ++ [v] ++ (vs ++ post) = pre ++ (v :: vs ++ post) := by simp
    rw [e2] at h1
    show List.map _ (List.range' pre.length (vs.length + 1)) = _
    rw [List.range'_succ, List.map_cons, h0, h1]

/-- One word of the multiplexer: `((a ≠ u) ∧ c) ≠ a` is `u` if `c`, else `a`. -/
theorem mux_block (c : Bool) (a u : List Bool) (h : a.length = u.length) :
    List.zipWith (fun x y => x != y)
        (List.zipWith (fun x y => x && y) (List.zipWith (fun x y => x != y) a u)
          (List.replicate a.length c)) a
      = if c = true then u else a := by
  induction a generalizing u with
  | nil =>
    cases u with
    | nil => cases c <;> rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases u with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      have := ih ys h'
      cases c
      · simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, this]
        cases x <;> cases y <;> simp
      · simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, this]
        cases x <;> cases y <;> simp

/-- The bitwise multiplexer computes `overwrite`. -/
theorem mux_overwrite (k : Nat) (u : List Bool) (hu : u.length = k) (bs L : List Bool)
    (hL : L.length = k * bs.length) :
    List.zipWith (fun x y => x != y)
        (List.zipWith (fun x y => x && y)
          (List.zipWith (fun x y => x != y) L (List.replicate bs.length u).flatten)
          (bs.map (fun c => List.replicate k c)).flatten) L
      = overwrite k u bs L := by
  induction bs generalizing L with
  | nil =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hL)
    subst this; rfl
  | cons c cs ih =>
    have hL' : L.length = k * cs.length + k := by rw [hL, List.length_cons, Nat.mul_succ]
    have hd : (L.drop k).length = k * cs.length := by rw [List.length_drop, hL']; omega
    have ht : (L.take k).length = k := by rw [List.length_take, hL']; omega
    have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have hU : (List.replicate (c :: cs).length u).flatten
        = u ++ (List.replicate cs.length u).flatten := by
      simp [List.replicate_succ]
    have hB : ((c :: cs).map (fun c => List.replicate k c)).flatten
        = List.replicate k c ++ (cs.map (fun c => List.replicate k c)).flatten := by
      simp
    have hX : List.zipWith (fun x y => x != y) L (u ++ (List.replicate cs.length u).flatten)
        = List.zipWith (fun x y => x != y) (L.take k) u
          ++ List.zipWith (fun x y => x != y) (L.drop k) (List.replicate cs.length u).flatten := by
      conv => lhs; rw [hsplit]
      exact List.zipWith_append (by rw [ht, hu])
    have hXl : (List.zipWith (fun x y => x != y) (L.take k) u).length = k := by
      simp [ht, hu]
    have hY : List.zipWith (fun x y => x && y)
          (List.zipWith (fun x y => x != y) (L.take k) u
            ++ List.zipWith (fun x y => x != y) (L.drop k) (List.replicate cs.length u).flatten)
          (List.replicate k c ++ (cs.map (fun c => List.replicate k c)).flatten)
        = List.zipWith (fun x y => x && y) (List.zipWith (fun x y => x != y) (L.take k) u)
            (List.replicate k c)
          ++ List.zipWith (fun x y => x && y)
            (List.zipWith (fun x y => x != y) (L.drop k) (List.replicate cs.length u).flatten)
            (cs.map (fun c => List.replicate k c)).flatten :=
      List.zipWith_append (by rw [hXl]; simp)
    have hYl : (List.zipWith (fun x y => x && y)
        (List.zipWith (fun x y => x != y) (L.take k) u) (List.replicate k c)).length = k := by
      simp [ht, hu]
    rw [hU, hB, hX, hY]
    conv => lhs; arg 3; rw [hsplit]
    rw [List.zipWith_append (by rw [hYl, ht])]
    rw [ih _ hd]
    have hblock := mux_block c (L.take k) u (by rw [ht, hu])
    rw [ht] at hblock
    rw [hblock]
    rfl

theorem fix_eq (b : List Bool) (hb : 2 ≤ b.length) :
    fix b = (b.getD 0 false || !two b) :: (b.getD 1 false || !two b) :: b.drop 2 := by
  match b, hb with
  | b0 :: b1 :: rest, _ =>
    unfold fix
    cases h : two (b0 :: b1 :: rest) <;> simp

end FGOWF
