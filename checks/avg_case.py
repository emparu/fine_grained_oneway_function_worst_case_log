# Monte Carlo checks of two average-case claims.
import random, math
random.seed(20261127)

# (1) Selector form V1 on uniformly random inputs: an inverter that only looks at the first 20 words.
def trial_v1(w):
    k, m = 2*w, 2**w
    u = random.getrandbits(k)
    b = [random.getrandbits(1) for _ in range(m)]
    if sum(b) < 2: b[0] = b[1] = 1
    L = [random.getrandbits(k) for _ in range(m)]
    y = [u if b[j] else L[j] for j in range(m)]
    # inverter: any equal pair among the first 20 words
    seen = {}
    for j in range(20):
        if y[j] in seen:
            a = seen[y[j]]
            # preimage (u', b', L') = (y[j], indicator{a,j}, y); check it maps to y
            bp = [0]*m; bp[a] = bp[j] = 1
            out = [y[j] if bp[t] else y[t] for t in range(m)]
            return out == y
        seen[y[j]] = j
    return False
T = 400000
ok = sum(trial_v1(5) for _ in range(T))
print(f"V1, w=5 (N={2*5*32+32+10} bits): 20-word inverter succeeds on {ok}/{T} = {ok/T:.6f}; predicted failure {21/2**20:.2e}")

# (2) Address form V2: number K of colliding pairs in a random list with one planted collision.
def trial_v2(w):
    k, m = 2*w, 2**w
    L = [random.getrandbits(k) for _ in range(m)]
    i = random.randrange(m); j = random.randrange(m - 1); j = j if j < i else j + 1
    L[j] = L[i]
    cnt = {}
    for v in L: cnt[v] = cnt.get(v, 0) + 1
    return sum(c*(c-1)//2 for c in cnt.values())
for w in (8, 10):
    T = 40000
    Ks = [trial_v2(w) for _ in range(T)]
    print(f"V2, w={w}: P[K=1]={sum(K==1 for K in Ks)/T:.3f} (e^-1/2={math.exp(-.5):.3f}); "
          f"P[K odd]={sum(K%2==1 for K in Ks)/T:.3f} ((1+e^-1)/2={(1+math.exp(-1))/2:.3f})")
