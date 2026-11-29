# Exhaustive sanity check of the two planting maps for small w.
# V1 (selector form):  plant(u, b, L)  -- write u into every position selected by fix(b)
# V2 (address form):   plant2(i, d, L) -- copy word i onto word j = i xor d' (d' = d, or 1 if d = 0)
import itertools, sys

def words(bits, k, m):
    return [tuple(bits[t*k:(t+1)*k]) for t in range(m)]

def has_collision(bits, k, m):
    ws = words(bits, k, m)
    return len(set(ws)) < len(ws)

def fix(b):
    if sum(b) >= 2:
        return list(b)
    return [1, 1] + list(b[2:])

def plant(u, b, L, k, m):
    bp = fix(b)
    out = []
    for j in range(m):
        out += list(u) if bp[j] else list(L[j*k:(j+1)*k])
    return tuple(out)

def plant2(i, d, L, k, m, w):
    dd = d if d != 0 else 1
    j = i ^ dd
    out = list(L)
    out[j*k:(j+1)*k] = L[i*k:(i+1)*k]
    return tuple(out)

for w in (1, 2):
    k, m = 2*w, 2**w
    n = k*m
    col = {y for y in itertools.product((0, 1), repeat=n) if has_collision(y, k, m)}
    img1 = set()
    for u in itertools.product((0, 1), repeat=k):
        for b in itertools.product((0, 1), repeat=m):
            for L in itertools.product((0, 1), repeat=n):
                img1.add(plant(u, b, L, k, m))
    img2 = set()
    for i in range(m):
        for d in range(m):
            for L in itertools.product((0, 1), repeat=n):
                img2.add(plant2(i, d, L, k, m, w))
    print(f"w={w}: n={n}, |COL|={len(col)} of {2**n};  image(V1)==COL: {img1 == col};  image(V2)==COL: {img2 == col}")
