# Check the split between Statements/ and Proofs/.
#
#  1. Files under Statements/ hold definitions only. Outside comments there is no theorem,
#     lemma, example, instance, axiom, sorry, admit, native_decide, #eval, #print, #check,
#     opaque, unsafe, partial, implemented_by or extern. Tactic blocks (`by`) inside
#     definitions are counted and reported, not rejected.
#  2. Files under Statements/ import only Statements.* and Mathlib.*.
#  3. Every proposition `def X : Prop` declared inside a namespace ending in `Statements`
#     says in its docstring "Proved as `NAME`", and some file under Proofs/ contains both
#     `theorem <last part of NAME> : Statements.X` and `#print axioms NAME`.
#  4. If a build log is given, it must report NAME with no axioms other than propext,
#     Classical.choice and Quot.sound.
#
# Reads files only. Usage: python3 layout_check.py <project root> [build log]
import os, re, sys

root = sys.argv[1]
log = open(sys.argv[2], encoding='utf-8').read() if len(sys.argv) > 2 else None
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = ['theorem', 'lemma', 'example', 'instance', 'axiom', 'sorry', 'admit', 'native_decide',
             '#eval', '#print', '#check', 'opaque', 'unsafe', 'partial', 'implemented_by', 'extern']

def strip_comments(t):
    """Remove Lean line comments and (nested) block comments, keeping line breaks."""
    out, i, depth = [], 0, 0
    while i < len(t):
        two = t[i:i + 2]
        if two == '/-':
            depth += 1; i += 2
        elif two == '-/' and depth:
            depth -= 1; i += 2
        elif depth:
            out.append('\n' if t[i] == '\n' else ' '); i += 1
        elif two == '--':
            while i < len(t) and t[i] != '\n': i += 1
        else:
            out.append(t[i]); i += 1
    return ''.join(out)

def lean_files(sub):
    res = []
    for d, _, fs in os.walk(os.path.join(root, sub)):
        res += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    return sorted(res)

ok = True
def fail(msg):
    global ok
    ok = False
    print('FAIL  ' + msg)

stmt_files, proof_files = lean_files('Statements'), lean_files('Proofs')
proofs = {p: open(p, encoding='utf-8').read() for p in proof_files}
print(f'{len(stmt_files)} files under Statements/, {len(proof_files)} files under Proofs/')

props = []   # (statement file, proposition, name of the proving theorem)
for p in stmt_files:
    rel = os.path.relpath(p, root)
    text = open(p, encoding='utf-8').read()
    code = strip_comments(text)
    # 1. definitions only
    for w in FORBIDDEN:
        pat = (r'(?<![\w.])' + re.escape(w) + r'(?![\w])') if w[0] != '#' else re.escape(w) + r'\b'
        hits = re.findall(pat, code)
        if hits: fail(f'{rel}: {len(hits)} occurrence(s) of `{w}` outside comments')
    nby = len(re.findall(r':=\s*by\b', code))
    decls = re.findall(r'^\s*(?:noncomputable\s+)?(def|structure|inductive|abbrev)\s', code, re.M)
    # 2. imports
    imps = re.findall(r'^import\s+(\S+)', code, re.M)
    bad = [m for m in imps if not (m.startswith('Statements.') or m.startswith('Mathlib.'))]
    if bad: fail(f'{rel}: imports outside Statements/ and Mathlib: {bad}')
    # 3. propositions and the theorems that prove them
    ns, here = [], []
    lines = text.split('\n')
    for k, line in enumerate(lines):
        m = re.match(r'^(namespace|section)\s*(\S*)', line)
        if m: ns.append((m.group(1), m.group(2))); continue
        m = re.match(r'^end\b\s*(\S*)', line)
        if m and ns: ns.pop(); continue
        m = re.match(r'^def\s+(\w+)\s*:\s*Prop\s*:=', line)
        full = '.'.join(n for kind, n in ns if kind == 'namespace' and n)
        if m and full.split('.')[-1:] == ['Statements']:
            j = k - 1
            while j >= 0 and not lines[j].lstrip().startswith('/--'): j -= 1
            doc = '\n'.join(lines[j:k])
            pm = re.search(r'Proved as `([\w.]+)`', doc)
            if not pm:
                fail(f'{rel}: {m.group(1)} does not name the theorem that proves it'); continue
            here.append(m.group(1)); props.append((rel, m.group(1), pm.group(1)))
    print(f'  {rel}: {len(decls)} definitions, {len(here)} propositions'
          + (f', {nby} tactic block(s) inside definitions' if nby else '')
          + f'; imports {imps if imps else "nothing"}')

print()
for rel, X, name in props:
    short = name.split('.')[-1]
    pat = re.compile(r'theorem\s+' + re.escape(short) + r'\s*:\s*Statements\.' + re.escape(X) + r'(?:\.\{\w+\})?\s*:=')
    where = [p for p, t in proofs.items() if pat.search(t) and ('#print axioms ' + name) in t]
    if len(where) != 1:
        fail(f'{X}: expected one proof file with `theorem {short} : Statements.{X}`, found {len(where)}'); continue
    line = f'ok    {X:28s} proved by {name:44s} in {os.path.relpath(where[0], root)}'
    if log is not None:
        m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
        if not m:
            fail(f'{X}: {name} is not reported in the build log'); continue
        ax = {a.strip() for a in m.group(1).split(',') if a.strip()}
        if not ax <= ALLOWED:
            fail(f'{X}: {name} uses axioms {sorted(ax - ALLOWED)}'); continue
        line += f'   axioms: {", ".join(sorted(ax))}'
    print(line)

print()
print(f'{len(props)} propositions; all checks passed: {ok}')
sys.exit(0 if ok else 1)
