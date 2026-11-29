# Static scan of the import closure of the upstream list-distinctness theorem.
# Reads files only; does not build anything.
import re, sys, os
root = sys.argv[1]            # .../openai-math/lean
starts = sys.argv[2:]
seen, stack = {}, list(starts)
imp = re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', re.M)
other = set()
while stack:
    mod = stack.pop()
    if mod in seen: continue
    path = os.path.join(root, mod.replace('.', '/') + '.lean')
    if not os.path.exists(path):
        other.add(mod.split('.')[0]); seen[mod] = None; continue
    txt = open(path, encoding='utf-8').read()
    seen[mod] = txt
    for m in imp.findall(txt):
        if m not in seen: stack.append(m)
files = {m: t for m, t in seen.items() if t is not None}
lines = sum(t.count('\n') for t in files.values())
print(f"OAI modules in closure: {len(files)}; lines: {lines}; external roots imported: {sorted(other)}")
pats = {'sorry': r'\bsorry\b', 'axiom decl': r'^\s*(?:private\s+|protected\s+)?axiom\s', 'native_decide': r'native_decide',
        'ofReduceBool': r'ofReduceBool', 'implemented_by': r'implemented_by', 'extern': r'@\[extern', 'unsafe': r'\bunsafe\b',
        'opaque': r'^\s*opaque\s', 'admit': r'\badmit\b', 'set_option debug': r'debug\.skipKernelTC'}
for name, pat in pats.items():
    hits = [(m, len(re.findall(pat, t, re.M))) for m, t in files.items() if re.search(pat, t, re.M)]
    print(f"{name:18s}: {sum(c for _, c in hits)} occurrences in {len(hits)} files", (hits[:3] if hits else ''))
