import Proofs.FGOWF.Basic

/-!
Three program schemes used to glue circuits together, with their exact gate counts:
`fetch` (copy chosen stack positions to the top), `zipAt` (apply a binary gate
position-wise to two blocks of the stack) and `allAt` (conjunction of a block).
-/

namespace FGOWF

/-- Copy gate. -/
def cp (p : Nat) : Gate := ⟨fun a _ => a, p, p⟩

/-- Push the values found at the given stack positions; the first position ends on top. -/
def fetch : List Nat → List Gate
  | [] => []
  | p :: ps => fetch ps ++ [cp (p + ps.length)]

theorem length_fetch (sel : List Nat) : (fetch sel).length = sel.length := by
  induction sel with
  | nil => rfl
  | cons p ps ih => simp [fetch, ih]

theorem run_fetch (sel : List Nat) (s : List Bool) :
    run (fetch sel) s = sel.map (fun p => s.getD p false) ++ s := by
  induction sel with
  | nil => rfl
  | cons p ps ih =>
    have key : (ps.map (fun p => s.getD p false) ++ s).getD (p + ps.length) false
        = s.getD p false := by
      have h := getD_app_right (ps.map (fun p => s.getD p false)) s p
      rw [List.length_map, Nat.add_comm] at h
      exact h
    show run (fetch ps ++ [cp (p + ps.length)]) s = _
    rw [run_append, ih]
    simp only [run, cp, key, List.map_cons, List.cons_append]

theorem WF_fetch (sel : List Nat) (k : Nat) (h : ∀ p ∈ sel, p < k) : WF (fetch sel) k := by
  induction sel with
  | nil => trivial
  | cons p ps ih =>
    show WF (fetch ps ++ [cp (p + ps.length)]) k
    rw [WF_append, length_fetch]
    refine ⟨ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), ?_, ?_, trivial⟩
    · show p + ps.length < k + ps.length
      have := h p (List.mem_cons_self ..)
      omega
    · show p + ps.length < k + ps.length
      have := h p (List.mem_cons_self ..)
      omega

/-- Apply `op` position-wise to the block of length `l` at depth `p` and the block of
length `l` at depth `q`; the results are pushed in order (first pair on top). -/
def zipAt (op : Bool → Bool → Bool) : Nat → Nat → Nat → List Gate
  | _, _, 0 => []
  | p, q, l + 1 => zipAt op (p + 1) (q + 1) l ++ [⟨op, p + l, q + l⟩]

theorem length_zipAt (op : Bool → Bool → Bool) (p q l : Nat) : (zipAt op p q l).length = l := by
  induction l generalizing p q with
  | zero => rfl
  | succ l ih => simp [zipAt, ih]

theorem run_zipAt (op : Bool → Bool → Bool) (l p q : Nat) (s a b : List Bool)
    (ha : a.length = l) (hb : b.length = l)
    (hpa : ∀ t, t < l → s.getD (p + t) false = a.getD t false)
    (hqb : ∀ t, t < l → s.getD (q + t) false = b.getD t false) :
    run (zipAt op p q l) s = List.zipWith op a b ++ s := by
  induction l generalizing p q a b with
  | zero =>
    cases a with
    | nil => rfl
    | cons x xs => simp at ha
  | succ l ih =>
    match a, b, ha, hb with
    | a0 :: a', b0 :: b', ha, hb =>
      have ha' : a'.length = l := by simpa using ha
      have hb' : b'.length = l := by simpa using hb
      have h1 := ih (p + 1) (q + 1) a' b' ha' hb'
        (fun t ht => by
          have h := hpa (t + 1) (by omega)
          have e : p + 1 + t = p + (t + 1) := by omega
          rw [e, h]; simp)
        (fun t ht => by
          have h := hqb (t + 1) (by omega)
          have e : q + 1 + t = q + (t + 1) := by omega
          rw [e, h]; simp)
      have hz : (List.zipWith op a' b').length = l := by simp [ha', hb']
      have e1 : (List.zipWith op a' b' ++ s).getD (p + l) false = a0 := by
        have h := getD_app_right (List.zipWith op a' b') s p
        rw [hz, Nat.add_comm] at h
        rw [h]
        have h0 := hpa 0 (by omega)
        simpa using h0
      have e2 : (List.zipWith op a' b' ++ s).getD (q + l) false = b0 := by
        have h := getD_app_right (List.zipWith op a' b') s q
        rw [hz, Nat.add_comm] at h
        rw [h]
        have h0 := hqb 0 (by omega)
        simpa using h0
      show run (zipAt op (p + 1) (q + 1) l ++ [⟨op, p + l, q + l⟩]) s = _
      rw [run_append, h1]
      show op _ _ :: _ = _
      rw [e1, e2]
      rfl

theorem WF_zipAt (op : Bool → Bool → Bool) (l p q k : Nat) (hp : p + l ≤ k) (hq : q + l ≤ k) :
    WF (zipAt op p q l) k := by
  induction l generalizing p q with
  | zero => trivial
  | succ l ih =>
    show WF (zipAt op (p + 1) (q + 1) l ++ [⟨op, p + l, q + l⟩]) k
    rw [WF_append, length_zipAt]
    refine ⟨ih (p + 1) (q + 1) (by omega) (by omega), ?_, ?_, trivial⟩
    · show p + l < k + l
      omega
    · show q + l < k + l
      omega

/-- Conjunction of the block of length `l` at depth `p`; pushes `l + 1` values, the
last of which (the top) is the conjunction. -/
def allAt : Nat → Nat → List Gate
  | _, 0 => [⟨fun _ _ => true, 0, 0⟩]
  | p, l + 1 => allAt (p + 1) l ++ [⟨fun x y => x && y, 0, p + l + 1⟩]

theorem length_allAt (p l : Nat) : (allAt p l).length = l + 1 := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih => simp [allAt, ih]

theorem getD_zero_eq_headD (r : List Bool) : r.getD 0 false = r.headD false := by
  cases r <;> rfl

theorem head_run_allAt (l p : Nat) (s a : List Bool) (ha : a.length = l)
    (hpa : ∀ t, t < l → s.getD (p + t) false = a.getD t false) :
    (run (allAt p l) s).headD false = a.all (fun x => x) := by
  induction l generalizing p a with
  | zero =>
    cases a with
    | nil => rfl
    | cons x xs => simp at ha
  | succ l ih =>
    match a, ha with
    | a0 :: a', ha =>
      have ha' : a'.length = l := by simpa using ha
      have h1 := ih (p + 1) a' ha'
        (fun t ht => by
          have h := hpa (t + 1) (by omega)
          have e : p + 1 + t = p + (t + 1) := by omega
          rw [e, h]; simp)
      obtain ⟨T, hT, hR⟩ := run_split (allAt (p + 1) l) s
      rw [length_allAt] at hT
      have e2 : (run (allAt (p + 1) l) s).getD (p + l + 1) false = a0 := by
        rw [hR]
        have h := getD_app_right T s p
        rw [hT] at h
        have e : p + l + 1 = l + 1 + p := by omega
        rw [e, h]
        have h0 := hpa 0 (by omega)
        simpa using h0
      show (run (allAt (p + 1) l ++ [⟨fun x y => x && y, 0, p + l + 1⟩]) s).headD false = _
      rw [run_append]
      show ((run (allAt (p + 1) l) s).getD 0 false && (run (allAt (p + 1) l) s).getD (p + l + 1) false) = _
      rw [e2, getD_zero_eq_headD, h1]
      simp [Bool.and_comm]

theorem WF_allAt (l p k : Nat) (hk : 0 < k) (hp : p + l ≤ k) : WF (allAt p l) k := by
  induction l generalizing p with
  | zero => exact ⟨hk, hk, trivial⟩
  | succ l ih =>
    show WF (allAt (p + 1) l ++ [⟨fun x y => x && y, 0, p + l + 1⟩]) k
    rw [WF_append, length_allAt]
    refine ⟨ih (p + 1) (by omega), ?_, ?_, trivial⟩
    · show 0 < k + (l + 1)
      omega
    · show p + l + 1 < k + (l + 1)
      omega

end FGOWF
