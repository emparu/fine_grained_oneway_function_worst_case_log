import Proofs.FGOWF.Main

/-!
Bridge to the upstream statement.

The definitions `Wire`, `Val`, `wd`, `word`, `tree`, `flatten`, `listBits` are copied from
`OAI/LinearAlgebra/MatrixExponent/Network.lean` and `ListBounds.lean` of github.com/openai/math
(commit 3344da5, Apache-2.0), and `toL`, `wl`, `app`, `toW`, `inputBits` from `ListDistinct.lean`
of github.com/rille111/matmul-9-4-listdistinct (commit 0556ffa, Apache-2.0), with `ℕ` written
`Nat`. `UpstreamForm w B` is, for one `w`, the shape of the conclusion of `circuit_lower` in
that file. Nothing from those repositories is imported or assumed here: the upstream theorem
enters only as the hypothesis `UpstreamForm w B`.
-/

namespace FGOWF

inductive Wire
  | bit
  | unit
  | pair (a b : Wire)

abbrev Val : Wire → Type
  | .bit => Bool
  | .unit => Unit
  | .pair a b => Val a × Val b

instance valDecidableEq : (a : Wire) → DecidableEq (Val a)
  | .bit => inferInstanceAs (DecidableEq Bool)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .pair a b =>
    letI := valDecidableEq a
    letI := valDecidableEq b
    inferInstanceAs (DecidableEq (Val a × Val b))

abbrev word : Nat → Wire
  | 0 => .unit
  | n + 1 => .pair .bit (word n)

abbrev tree : Nat → Wire → Wire
  | 0, a => a
  | w + 1, a => .pair (tree w a) (tree w a)

def flatten {a : Wire} : (w : Nat) → Val (tree w a) → List (Val a)
  | 0, x => [x]
  | w + 1, x => flatten w x.1 ++ flatten w x.2

/-- A list contains `2^w` records, each with `2*w` bits. -/
def listBits (w : Nat) : Nat := 2 * w * 2 ^ w

def toL : (k : Nat) → Val (word k) → List Bool
  | 0, _ => []
  | k + 1, x => x.1 :: toL k x.2

def wl : Wire → Nat
  | .bit => 1
  | .unit => 0
  | .pair a b => wl b + wl a

def app : (p q : Nat) → Val (.pair (word p) (word q)) → Val (word (q + p))
  | 0, _, x => x.2
  | p + 1, q, x => (x.1.1, app p q (x.1.2, x.2))

theorem toL_app : (p q : Nat) → (x : Val (.pair (word p) (word q))) →
    toL (q + p) (app p q x) = toL p x.1 ++ toL q x.2
  | 0, _, _ => rfl
  | p + 1, q, x => by
    change x.1.1 :: toL (q + p) (app p q (x.1.2, x.2)) = x.1.1 :: (toL p x.1.2 ++ toL q x.2)
    rw [toL_app p q]

def toW : (a : Wire) → Val a → Val (word (wl a))
  | .bit, x => (x, ())
  | .unit, _ => ()
  | .pair a b, x => app (wl a) (wl b) (toW a x.1, toW b x.2)

/-- The input bits of a bundle, left to right. -/
def inputBits (a : Wire) (x : Val a) : List Bool := toL (wl a) (toW a x)

theorem inputBits_pair (a b : Wire) (x : Val (.pair a b)) :
    inputBits (.pair a b) x = inputBits a x.1 ++ inputBits b x.2 :=
  toL_app (wl a) (wl b) _

/-- For one `w`: the shape of the upstream Boolean-circuit statement. -/
def UpstreamForm (w B : Nat) : Prop :=
  ∀ gs : List Gate, WF gs (listBits w) →
    (∀ x : Val (tree w (word (2 * w))),
      output gs (inputBits _ x) = decide (flatten w x).Nodup) → B ≤ gs.length

/-! ### New lemmas relating the two encodings -/

theorem inputBits_word : (k : Nat) → (x : Val (word k)) → inputBits (word k) x = toL k x
  | 0, _ => rfl
  | k + 1, x => by
    have h := inputBits_pair .bit (word k) x
    rw [inputBits_word k x.2] at h
    exact h

theorem length_toL : (k : Nat) → (x : Val (word k)) → (toL k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [toL, length_toL k x.2]

theorem toL_injective : (k : Nat) → (x y : Val (word k)) → toL k x = toL k y → x = y
  | 0, _, _, _ => rfl
  | k + 1, x, y, h => by
    simp only [toL, List.cons.injEq] at h
    exact Prod.ext h.1 (toL_injective k x.2 y.2 h.2)

theorem inputBits_tree (a : Wire) : (w : Nat) → (x : Val (tree w a)) →
    inputBits (tree w a) x = ((flatten w x).map (inputBits a)).flatten
  | 0, x => by simp [flatten]
  | w + 1, x => by
    have h := inputBits_pair (tree w a) (tree w a) x
    rw [inputBits_tree a w x.1, inputBits_tree a w x.2] at h
    rw [h]
    simp [flatten]

theorem length_flatten {a : Wire} : (w : Nat) → (x : Val (tree w a)) →
    (flatten w x).length = 2 ^ w
  | 0, _ => rfl
  | w + 1, x => by
    simp only [flatten, List.length_append, length_flatten w x.1, length_flatten w x.2]
    rw [Nat.pow_succ]; omega

theorem chunks_flatten (k : Nat) (ws : List (List Bool)) (h : ∀ v ∈ ws, v.length = k) :
    chunks k ws.length ws.flatten = ws := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.length = k := h v (List.mem_cons_self ..)
    show (v ++ vs.flatten).take k :: chunks k vs.length ((v ++ vs.flatten).drop k) = _
    rw [List.take_left' hv, List.drop_left' hv, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem nodup_map_of_injective {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (l : List α) : (l.map f).Nodup ↔ l.Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons, ih, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun ha => h1 ⟨a, ha, rfl⟩, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rintro ⟨b, hb, hfb⟩
      exact h1 (hf b a hfb ▸ hb)

/-- The bits of a list of words, cut into words, are the words. -/
theorem chunks_inputBits (k w : Nat) (x : Val (tree w (word k))) :
    chunks k (2 ^ w) (inputBits (tree w (word k)) x) = (flatten w x).map (toL k) := by
  rw [inputBits_tree]
  have e : (flatten w x).map (inputBits (word k)) = (flatten w x).map (toL k) := by
    apply List.map_congr_left
    intro v _
    exact inputBits_word k v
  rw [e]
  have hl : ((flatten w x).map (toL k)).length = 2 ^ w := by
    rw [List.length_map, length_flatten]
  have := chunks_flatten k ((flatten w x).map (toL k)) (by
    intro v hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact length_toL k z)
  rw [hl] at this
  exact this

theorem length_inputBits_tree (k w : Nat) (x : Val (tree w (word k))) :
    (inputBits (tree w (word k)) x).length = k * 2 ^ w := by
  induction w with
  | zero =>
    show (inputBits (word k) x).length = _
    rw [inputBits_word, length_toL]; simp
  | succ w ih =>
    have h := inputBits_pair (tree w (word k)) (tree w (word k)) x
    show (inputBits (.pair (tree w (word k)) (tree w (word k))) x).length = _
    rw [h, List.length_append, ih x.1, ih x.2, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

/-- The upstream statement implies the bit-string statement used in `inverter_lower_bound`. -/
theorem distinctnessNeeds_of_upstream (w B : Nat) (h : UpstreamForm w B) :
    DistinctnessNeeds (2 * w) (2 ^ w) B := by
  intro gs hwf hc
  apply h gs (by simpa [listBits] using hwf)
  intro x
  rw [hc _ (length_inputBits_tree (2 * w) w x), chunks_inputBits]
  apply decide_eq_decide.mpr
  exact nodup_map_of_injective (toL (2 * w)) (toL_injective (2 * w)) (flatten w x)

/-- **Main theorem, upstream form.** For `w ≥ 1`, write `n = 2w·2^w` and
`N = 2w + 2^w + n`. If the upstream statement holds at `w` with bound `B`, then every
circuit `G` inverting the planting map `{0,1}^N → {0,1}^n` on all its outputs has
`B ≤ size G + size F + N + 4n + 2`, for any circuit `F` computing the planting map. -/
theorem plant_inverter_lower_bound (w B : Nat) (hw : 1 ≤ w) (h : UpstreamForm w B)
    (F G : MCircuit)
    (hF : F.Computes (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w)))
    (hG : G.Inverts (2 * w * 2 ^ w) (2 * w + 2 ^ w + 2 * w * 2 ^ w) (plant (2 * w) (2 ^ w))) :
    B ≤ G.size + F.size + (2 * w + 2 ^ w + 2 * w * 2 ^ w) + 4 * (2 * w * 2 ^ w) + 2 := by
  have hm : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  exact inverter_lower_bound (2 * w) (2 ^ w) B (by omega) hm
    (distinctnessNeeds_of_upstream w B h) F G hF hG

end FGOWF
