# Check that the definitions of Statements/Linear.lean (namespace FGOWFUp.Linear) are textually
# the upstream ones from lean/ComparatorChallenges/ExactFourier.lean of openai/math.
# Each paragraph of the definitions region must occur, up to whitespace, in the upstream file.
# Reads files only. Usage: python3 linear_fidelity.py <openai-math checkout> <this project>
import re, sys
up = open(sys.argv[1] + '/lean/ComparatorChallenges/ExactFourier.lean', encoding='utf-8').read()
mine = open(sys.argv[2] + '/Statements/Linear.lean', encoding='utf-8').read()
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
upn = norm(up)
i = mine.index('namespace FGOWFUp.Linear') + len('namespace FGOWFUp.Linear')
j = mine.index('end FGOWFUp.Linear')
paras = [p for p in re.split(r'\n\s*\n', mine[i:j]) if p.strip()]
own = 0; same = 0; diff = []
for p in paras:
    if p.strip().startswith('-- ('): own += 1; continue      # my one-line note about `complexity`
    if norm(p) in upn: same += 1
    else: diff.append(p)
print(f'paragraphs in the definitions region: {len(paras)}; found verbatim upstream: {same}; my notes: {own}; not found: {len(diff)}')
for p in diff: print('--- not found upstream:\n' + p)
names = re.findall(r'^(?:noncomputable\s+)?(?:def|structure|inductive)\s+([\w.]+)', mine[i:j], re.M)
print('definitions:', ', '.join(names))
sys.exit(0 if not diff else 1)
