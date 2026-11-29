import Proofs.FGOWF.Plant

/-!
A three-gates-per-element scan computing "at least two entries are true".
-/

namespace FGOWF

/-- The two-bit automaton: `s1` = "seen one", `s2` = "seen two". -/
def scan2 : Bool → Bool → List Bool → Bool
  | _, s2, [] => s2
  | s1, s2, x :: xs => scan2 (s1 || x) (s2 || (s1 && x)) xs

theorem scan2_eq (s1 s2 : Bool) (xs : List Bool) :
    scan2 s1 s2 xs = (s2 || decide (2 ≤ (if s1 = true then 1 else 0) + xs.count true)) := by
  induction xs generalizing s1 s2 with
  | nil => cases s1 <;> cases s2 <;> simp [scan2]
  | cons x xs ih =>
    rw [scan2, ih]
    cases s1 <;> cases s2 <;> cases x <;> simp
    all_goals first | omega | (rw [← List.count_pos_iff]; omega)

theorem scan2_two (b : List Bool) : scan2 false false b = two b := by
  rw [scan2_eq]; simp [two]

/-- The scan program. Before each step the stack is `s1 :: s2 :: R`, and the next element
to read is at depth `p`. -/
def scanProg : Nat → Nat → List Gate
  | _, 0 => []
  | p, l + 1 =>
    [⟨fun x y => x && y, 0, p⟩, ⟨fun x y => x || y, 2, 0⟩, ⟨fun x y => x || y, 2, p + 2⟩]
      ++ scanProg (p + 4) l

theorem length_scanProg (p l : Nat) : (scanProg p l).length = 3 * l := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih => simp [scanProg, ih]; omega

theorem getD_cons3 (a b c : Bool) (S : List Bool) (i : Nat) :
    (a :: b :: c :: S).getD (i + 3) false = S.getD i false := by
  simp

theorem run_scanProg (l p : Nat) (s1 s2 : Bool) (R xs : List Bool) (hp : 2 ≤ p)
    (hl : xs.length = l)
    (hx : ∀ t, t < l → (s1 :: s2 :: R).getD (p + t) false = xs.getD t false) :
    (run (scanProg p l) (s1 :: s2 :: R)).getD 1 false = scan2 s1 s2 xs := by
  induction l generalizing p s1 s2 R xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => simp at hl
  | succ l ih =>
    match xs, hl with
    | x0 :: xs', hl =>
      have hl' : xs'.length = l := by simpa using hl
      have h0 : (s1 :: s2 :: R).getD p false = x0 := by
        have := hx 0 (by omega)
        simpa using this
      -- the three gates of one step
      have hstep : run (scanProg p (l + 1)) (s1 :: s2 :: R)
          = run (scanProg (p + 4) l)
              ((s1 || x0) :: (s2 || (s1 && x0)) :: ((s1 && x0) :: s1 :: s2 :: R)) := by
        show run ([⟨fun x y => x && y, 0, p⟩, ⟨fun x y => x || y, 2, 0⟩,
            ⟨fun x y => x || y, 2, p + 2⟩] ++ scanProg (p + 4) l) (s1 :: s2 :: R) = _
        rw [run_append]
        congr 1
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
        have h0' : R[q]?.getD false = x0 := by simpa using h0
        simp [run, h0']
      rw [hstep]
      rw [ih (p + 4) (s1 || x0) (s2 || (s1 && x0)) ((s1 && x0) :: s1 :: s2 :: R) xs' (by omega) hl']
      · rfl
      · intro t ht
        have h := hx (t + 1) (by omega)
        have e : p + 4 + t = (p + (t + 1)) + 3 := by omega
        rw [e]
        have e2 : ((s1 || x0) :: (s2 || (s1 && x0)) :: (s1 && x0) :: s1 :: s2 :: R).getD
            (p + (t + 1) + 3) false = (s1 :: s2 :: R).getD (p + (t + 1)) false :=
          getD_cons3 _ _ _ _ _
        rw [e2, h]
        simp

theorem WF_scanProg (l p K : Nat) (hK : 2 ≤ K) (hp : p + l ≤ K) : WF (scanProg p l) K := by
  induction l generalizing p K with
  | zero => trivial
  | succ l ih =>
    show WF ([⟨fun x y => x && y, 0, p⟩, ⟨fun x y => x || y, 2, 0⟩,
        ⟨fun x y => x || y, 2, p + 2⟩] ++ scanProg (p + 4) l) K
    rw [WF_append]
    refine ⟨⟨by show 0 < K; omega, by show p < K; omega,
      by show 2 < K + 1; omega, by show 0 < K + 1; omega,
      by show 2 < K + 1 + 1; omega, by show p + 2 < K + 1 + 1; omega, trivial⟩, ?_⟩
    exact ih (p + 4) (K + 3) (by omega) (by omega)

end FGOWF
