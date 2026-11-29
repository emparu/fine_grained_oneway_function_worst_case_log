/-!
# The circuit model

Boolean circuits over the full fan-in-2 basis, written as straight-line programs.
The cost of a circuit is its number of gates. Core Lean 4 only: this file imports nothing.

* `Gate`, `run`, `WF`, `output`: a straight-line program and its value on an input.
  These four definitions are copied verbatim (with `ℕ` written `Nat`) from `ListDistinct.lean`
  of github.com/rille111/matmul-9-4-listdistinct (commit 0556ffa, Apache-2.0), so that the
  lower bound proved there is a statement about exactly these objects.
  In the core project `fgowf-lean`, `checks/fidelity.py` compares the text with the upstream
  file. In the combined project `fgowf-upstream` the agreement is proved instead
  (`run_toR`, `WF_toR`, `output_toR` in `Proofs/FGOWFUp.lean`).
* `MCircuit`: a program together with a list of output positions.
* `MCircuit.Computes`: the circuit computes a given map on every input of a given length.
* `MCircuit.Inverts`: the circuit inverts a given map on every point of its image.

What the model does not contain: random bits, and any notion of success on a fraction of
inputs. Every statement in this folder is about deterministic circuits that are correct on
all inputs.
-/

namespace FGOWF

structure Gate where
  op : Bool → Bool → Bool
  i : Nat
  j : Nat

/-- A straight-line program. The value list is kept newest first; gate inputs
are positions in the current list. Every value may be read any number of times. -/
def run : List Gate → List Bool → List Bool
  | [], s => s
  | g :: gs, s => run gs (g.op (s.getD g.i false) (s.getD g.j false) :: s)

/-- Gates only read existing values. -/
def WF : List Gate → Nat → Prop
  | [], _ => True
  | g :: gs, k => g.i < k ∧ g.j < k ∧ WF gs (k + 1)

def output (gs : List Gate) (s : List Bool) : Bool := (run gs s).headD false

/-- A circuit with several outputs: a straight-line program together with the stack
positions (gates or inputs) that are read off as outputs. -/
structure MCircuit where
  gates : List Gate
  outs : List Nat

namespace MCircuit

def size (C : MCircuit) : Nat := C.gates.length

def eval (C : MCircuit) (s : List Bool) : List Bool :=
  C.outs.map (fun p => (run C.gates s).getD p false)

/-- Well-formed on `k` inputs: gates read existing values, outputs read existing values. -/
def WFOn (C : MCircuit) (k : Nat) : Prop :=
  WF C.gates k ∧ ∀ p ∈ C.outs, p < C.gates.length + k

/-- `C` computes `f` on all inputs of length `k`. -/
def Computes (C : MCircuit) (k : Nat) (f : List Bool → List Bool) : Prop :=
  C.WFOn k ∧ ∀ s, s.length = k → C.eval s = f s

/-- `G` inverts `f : {0,1}^N → {0,1}^n` in the worst case: on every image point `f x`
it outputs `N` bits that `f` maps back to `f x`. Nothing is required off the image. -/
def Inverts (G : MCircuit) (n N : Nat) (f : List Bool → List Bool) : Prop :=
  G.WFOn n ∧ G.outs.length = N ∧ ∀ x, x.length = N → f (G.eval (f x)) = f x

end MCircuit

end FGOWF
