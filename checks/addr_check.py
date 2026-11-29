# Checks for the address form of the planting map, as formalized in FGOWF/Address.lean:
#   plantAddr(u, a, c, L) = L with the word u written into positions val(a) and val(c);
#   if the two addresses coincide, the planting map's own rule also selects positions 0 and 1.
# (1) exhaustive: the image is exactly the set of lists with a repeated word (w = 1, 2)
# (2) Monte Carlo: an attack that reads only the first q words, on the selector form and on the address form
# (3) Monte Carlo: number K of equal pairs in a random output of the address form
import math
import numpy as np

def selector(a, c, m):
    sel = [(t == a) or (t == c) for t in range(m)]
    if sum(sel) < 2:
        sel[0] = sel[1] = True
    return sel

# ---------------------------------------------------------------- (1)
def range_check(w):
    k, m = 2 * w, 2 ** w
    n = k * m
    L = np.arange(2 ** n, dtype=np.uint32)
    mask = (1 << k) - 1
    ws = [(L >> (t * k)) & mask for t in range(m)]
    rep = np.zeros(2 ** n, dtype=bool)
    for i in range(m):
        for j in range(i + 1, m):
            rep |= (ws[i] == ws[j])
    img = np.zeros(2 ** n, dtype=bool)
    inputs = 0
    for u in range(2 ** k):
        for a in range(m):
            for c in range(m):
                sel = selector(a, c, m)
                y = L.copy()
                for t in range(m):
                    if sel[t]:
                        y = (y & np.uint32(~(mask << (t * k)) & 0xFFFFFFFF)) | np.uint32(u << (t * k))
                img[y] = True
                inputs += len(L)
    return inputs, int(rep.sum()), int(img.sum()), bool((img == rep).all())

for w in (1, 2):
    inputs, nrep, nimg, same = range_check(w)
    print(f"(1) w={w}: {inputs} inputs (= 2^{4*w + 2*w*2**w}); lists with a repeated word: {nrep}; "
          f"image size: {nimg}; image == lists with a repeated word: {same}")

# ---------------------------------------------------------------- (2)
rng = np.random.default_rng(20261128)

def has_dup(rows):
    s = np.sort(rows, axis=1)
    return (s[:, 1:] == s[:, :-1]).any(axis=1)

def attack_address(w, q, T):
    # outputs of the address form restricted to the first q positions (the attack reads nothing else)
    k, m = 2 * w, 2 ** w
    y = rng.integers(0, 2 ** k, size=(T, q), dtype=np.int64)
    u = rng.integers(0, 2 ** k, size=T, dtype=np.int64)
    a = rng.integers(0, m, size=T); c = rng.integers(0, m, size=T)
    same = (a == c)
    rows = np.arange(T)
    for pos in (a, c):
        ok = pos < q
        y[rows[ok], pos[ok]] = u[ok]
    # coinciding addresses: positions 0 and 1 are selected as well
    y[rows[same], 0] = u[same]; y[rows[same], 1] = u[same]
    return int(has_dup(y).sum())

def attack_selector(w, q, T):
    k, m = 2 * w, 2 ** w
    y = rng.integers(0, 2 ** k, size=(T, q), dtype=np.int64)
    u = rng.integers(0, 2 ** k, size=T, dtype=np.int64)
    b = rng.integers(0, 2, size=(T, q), dtype=np.int64).astype(bool)   # selector bits of the first q positions
    # the rule "fewer than two ones in the whole selector" has probability about (m+1)/2^m and is ignored here
    y = np.where(b, u[:, None], y)
    return int(has_dup(y).sum())

T = 1_000_000
for w, q in ((10, 20), (10, 100), (14, 100)):
    m = 2 ** w
    sa = attack_address(w, q, T)
    ss = attack_selector(w, q, T)
    # both planted positions among the first q, or an accidental equal pair there, or coinciding addresses
    pred = (q * (q - 1)) / (m * (m - 1)) + (q * (q - 1) / 2) / 2 ** (2 * w) + 1 / m
    print(f"(2) w={w}, m={m}, attack reads the first q={q} words, {T} trials: "
          f"selector form inverted on {ss} ({ss / T:.6f}); address form inverted on {sa} ({sa / T:.6f}; "
          f"predicted about {pred:.6f})")

# ---------------------------------------------------------------- (3)
def k_counts(w, T, batch=4000):
    k, m = 2 * w, 2 ** w
    out = []
    done = 0
    while done < T:
        t = min(batch, T - done)
        y = rng.integers(0, 2 ** k, size=(t, m), dtype=np.int64)
        u = rng.integers(0, 2 ** k, size=t, dtype=np.int64)
        a = rng.integers(0, m, size=t); c = rng.integers(0, m, size=t)
        rows = np.arange(t)
        y[rows, a] = u; y[rows, c] = u
        same = (a == c)
        y[rows[same], 0] = u[same]; y[rows[same], 1] = u[same]
        for r in range(t):
            _, cnt = np.unique(y[r], return_counts=True)
            out.append(int((cnt * (cnt - 1) // 2).sum()))
        done += t
    return np.array(out)

for w in (8, 10):
    T3 = 40000
    K = k_counts(w, T3)
    print(f"(3) w={w}, {T3} random outputs of the address form: P[K=1]={np.mean(K == 1):.4f} "
          f"(e^-1/2={math.exp(-0.5):.4f}); P[K odd]={np.mean(K % 2 == 1):.4f} "
          f"((1+e^-1)/2={(1 + math.exp(-1)) / 2:.4f}); P[K>=1]={np.mean(K >= 1):.4f}")
