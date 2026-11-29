# Check that the definitions copied into the core-Lean development are textually identical
# (up to ℕ -> Nat and whitespace) to the upstream ones. The four program definitions are in
# Statements/Circuits.lean, the twelve encoding definitions in Proofs/FGOWF/Bridge.lean.
# Usage: python3 fidelity.py <openai-math checkout> <matmul-9-4-listdistinct checkout> <this project>
import re, sys
OAI, ROBIN, MINE = sys.argv[1], sys.argv[2], sys.argv[3]
def norm(t):
    t = t.replace('ℕ', 'Nat')
    return re.sub(r'\s+', ' ', t).strip()
oai_net = norm(open(OAI + '/lean/OAI/LinearAlgebra/MatrixExponent/Network.lean').read())
oai_lb  = norm(open(OAI + '/lean/OAI/LinearAlgebra/MatrixExponent/ListBounds.lean').read())
robin   = norm(open(ROBIN + '/ListDistinct.lean').read())
mine_basic  = open(MINE + '/Statements/Circuits.lean').read()
mine_bridge = open(MINE + '/Proofs/FGOWF/Bridge.lean').read()

def block(src, start, end):
    i = src.index(start); j = src.index(end, i)
    return norm(src[i:j])

checks = [
 ("Gate (Robin)",      block(mine_basic, 'structure Gate', '/-- A straight-line'), robin),
 ("run (Robin)",       block(mine_basic, 'def run', '/-- Gates only read'), robin),
 ("WF (Robin)",        block(mine_basic, 'def WF', 'def output'), robin),
 ("output (Robin)",    block(mine_basic, 'def output', '/-- A circuit with several outputs'), robin),
 ("Wire (OAI)",        block(mine_bridge, 'inductive Wire', 'abbrev Val'), oai_net),
 ("Val (OAI)",         block(mine_bridge, 'abbrev Val', 'instance valDecidableEq'), oai_net),
 ("valDecidableEq",    block(mine_bridge, 'instance valDecidableEq', 'abbrev word'), oai_net),
 ("word (OAI)",        block(mine_bridge, 'abbrev word', 'abbrev tree'), oai_net),
 ("tree (OAI)",        block(mine_bridge, 'abbrev tree', 'def flatten'), oai_net),
 ("flatten (OAI)",     block(mine_bridge, 'def flatten', '/-- A list contains'), oai_net),
 ("listBits (OAI)",    block(mine_bridge, 'def listBits', 'def toL'), oai_lb),
 ("toL (Robin)",       block(mine_bridge, 'def toL', 'def wl'), robin),
 ("wl (Robin)",        block(mine_bridge, 'def wl', 'def app'), robin),
 ("app (Robin)",       block(mine_bridge, 'def app', 'theorem toL_app'), robin),
 ("toW (Robin)",       block(mine_bridge, 'def toW', '/-- The input bits'), robin),
 ("inputBits (Robin)", block(mine_bridge, 'def inputBits', 'theorem inputBits_pair'), robin),
]
ok = True
for name, mine, up in checks:
    good = mine in up
    ok &= good
    print(f"{'identical' if good else 'DIFFERENT':10s} {name}")
print("all identical:", ok)
