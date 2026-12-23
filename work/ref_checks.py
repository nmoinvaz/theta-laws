"""referee experiments on the premises of the draft of (261) that laws/inert_261.py does not test directly"""
import itertools, random, sys, time
import cypari2
sys.path.insert(0, "laws")
from inert_261 import *
from inert_257 import inert_primes
from inert_256_fit import cell_prime_table

d = int(sys.argv[1]); Q = int(sys.argv[2]) if len(sys.argv) > 2 else 60
t0 = time.time()
pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
pool = inert_primes(pari, d, Q)
en = Engine(pari, d, pool)
E = pari.ellinit(CURVES[d])
_, cell = cell_prime_table(pari, E, d, 400); cell = sorted(cell)
rng = random.Random(d)

def r2(D):
    D = D if D % 4 in (0, 1) else 4 * D
    F = pari.ellinit(pari.elltwist(E, D))
    try:
        r = pari.ellrank(F)
    except cypari2.PariError:
        raise SystemExit(f"ellrank error at D={D}")
    return int(r[1]) + int(r[2])

# (T1) W has dimension 2
rows, n = en.rows((), 0, [])
assert len(f2_solve(rows[:3], [0] * 3, n)[1]) == 2

# (T2) Sel_2(E_0) = A_s for D_0 = s n p_1, p_1 inert in L in each class mod 8, both parities
inertL = list(cell)
nL = 0
for s in (1, -1):
    a = len(en.relaxed((), s))
    for p1 in inertL:
        for n_ in (1, rng.choice(cell)):
            if n_ == p1: continue
            D0 = s * n_ * p1
            assert r2(D0) == a, (s, p1, n_, r2(D0), a)
            nL += 1
print(f"T2 d={d}: Sel_2(E^(s n p_1)) = A_s at {nL} twists (inert-in-L p_1 < 400, n = 1 or a cell prime), a = {len(en.relaxed((), 1))}, {len(en.relaxed((), -1))}")

# (T3, T4, T5) dim S^T, reciprocity (R), diagonal at every y in N, independence of C from choices
cnt = dict(S=0, R=0, diag=0, C=0)
for k in (1, 2, 3, 4, 5):
    s = 1 if k % 2 else -1
    sets = list(itertools.combinations(pool, k)); rng.shuffle(sets)
    for T in sets[:60]:
        L = en.law(T, s)
        R = en.relaxed(T, s); idx = en.idx(T)
        assert len(R) == L["a"] - L["v"] + k; cnt["S"] += 1
        # (R) on random pairs of S^T
        for _ in range(20):
            x = 0; y = 0
            for b in R:
                if rng.random() < .5: x ^= b
                if rng.random() < .5: y ^= b
            tot = 0
            for q in T:
                v1, c1, v2 = en.at(x, T, q); w1, e1, w2 = en.at(y, T, q)
                assert v1 == 0 and w1 == 0
                tot ^= (v2 & (c1 ^ (en.m[q] & v2) if False else 0))
                ux = c1 ^ (en.m[q] & v2); uy = e1 ^ (en.m[q] & w2)
                tot ^= (v2 & uy) ^ (ux & w2)
            assert tot == 0, (T, s); cnt["R"] += 1
        # C(y,y) = 0 for every y in N, with x_y from the support of y, any choice mod A
        a, v = L["a"], L["v"]
        phi = L["phi"]
        for y in range(1, 1 << k):
            if a and any(bin(r & y).count("1") & 1 for r in phi): continue
            sig = [q for i, q in enumerate(T) if y >> i & 1]
            x = en.ramified(sig, s)
            u = en.ur(x, sig, list(T))
            diag = sum(u[i] for i, q in enumerate(T) if y >> i & 1) & 1
            assert diag == 0, (T, y); cnt["diag"] += 1
print(f"T3-5 d={d}: dim S^T = a - v + k at {cnt['S']} sets; (R) at {cnt['R']} random pairs; C(y,y) = 0 at {cnt['diag']} vectors y of N (all of N, not a basis)")

# (T6) the theorem for D = eps m at both signs, with s = eps (-1)^k, every set k <= 4 of q <= 60 plus n
bad = 0; tot = 0
for k in (1, 2, 3, 4):
    for T in itertools.combinations(pool, k):
        for eps in (1, -1):
            s = eps * (-1) ** k
            m0 = 1
            for q in T: m0 *= q
            for n_ in (1, rng.choice(cell)):
                if n_ in T: continue
                m = m0 * n_
                D = eps * m if (eps * m) % 4 == 1 else 4 * eps * m
                if abs(D) > 20000: continue
                tot += 1
                if len(en.sel(T, s)) != r2(D): bad += 1
print(f"T6 d={d}: dim Sel_2(E^(D)) = law(T, s = eps (-1)^k) at D = eps m, both signs: {tot} twists, failures {bad}")
print(f"done {time.time()-t0:.0f}s")
