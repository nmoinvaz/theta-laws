import sys, random, itertools
sys.path.insert(0, "/home/sprite/w46/laws")
import numpy as np
import inert_kappa_field as KF
d = int(sys.argv[1])
c = KF.nwinit(d)
pari, F, Lb, R = c["pari"], c["F"], c["Lb"], c["R"]
xiE = c["xiE"]; pol = F.nf_get_pol()
rng = random.Random(11)
def tr(g): return pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, g)))
def nm(g): return pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))
def mul(a, b): return pari.lift(pari.Mod(a * b, pol))
def phi(g, pr): return int(pari.nfhilbert(Lb, tr(g), -xiE * nm(g), pr) == -1)
ZK = list(c["F"].nf_get_zk())
def rnd():
    return pari.lift(sum(rng.randint(-6, 6) * ZK[i] for i in range(6)))
def over(W, pr):
    return int(pari.nfeltval(F, pari.lift(pari.subst(pari.lift(pari.nfbasistoalg(Lb, pr[1])), "t", c["theta"])), W)) > 0
def rank_cols(X):
    X = [list(r) for r in X]; piv = []; rows = [int("".join(map(str, r)), 2) for r in X]
    return rows
def greedy(vecs):
    """indices of a maximal independent subset (vecs: ints)"""
    basis = {}; idx = []
    for i, v in enumerate(vecs):
        w = v
        while w:
            h = w.bit_length() - 1
            if h in basis: w ^= basis[h]
            else:
                basis[h] = w; idx.append(i); break
    return idx
for pr in c["lprs"]:
    Ws = [W for W in c["fprs"] if int(W[0]) == int(pr[0]) and over(W, pr)]
    p = int(pr[0])
    ptag = (p, int(pr[2]), len(Ws), [(int(W[2]), int(W[3])) for W in Ws])
    pool = []
    while len(pool) < 50:
        a = rnd()
        if a == 0: continue
        if p == 2 and any(int(pari.nfeltval(F, a, W)) != 0 for W in Ws): continue
        pool.append(a)
    if p != 2:
        pool += [KF.generator_of(c, W) for W in Ws]
    tp = pool + [rnd() for _ in range(30)]
    funcs = [(W, t) for W in Ws for t in tp]
    X = np.array([[int(pari.nfhilbert(F, a, t, W) == -1) for (W, t) in funcs] for a in pool], dtype=np.int64)
    # independent columns then rows
    cols = greedy([int("".join(map(str, X[:, j])), 2) for j in range(X.shape[1])])
    Xc = X[:, cols]
    rws = greedy([int("".join(map(str, Xc[i])), 2) for i in range(Xc.shape[0])])
    m = len(cols)
    assert len(rws) == m, (m, len(rws))
    M = Xc[rws]
    # table
    T = np.zeros(1 << m, dtype=np.int64); seen = {}
    for e in range(1 << m):
        g = pari(1)
        for k in range(m):
            if e >> k & 1: g = mul(g, pool[rws[k]])
        if tr(g) == 0: g = mul(g, mul(pool[0], pool[0]))
        chi = tuple((np.array([e >> k & 1 for k in range(m)]) @ M) % 2)
        key = int("".join(map(str, chi)), 2)
        assert key not in seen
        seen[key] = 1
        T[key] = phi(g, pr)
    # verify at random elements
    bad = 0
    for _ in range(100):
        g = rnd()
        if g == 0 or tr(g) == 0: continue
        if p == 2 and any(int(pari.nfeltval(F, g, W)) != 0 for W in Ws): continue
        chi = [int(pari.nfhilbert(F, g, funcs[j][1], funcs[j][0]) == -1) for j in cols]
        key = int("".join(map(str, chi)), 2)
        bad += (T[key] != phi(g, pr))
    # ANF via Mobius
    A = T.copy()
    for i in range(m):
        for s in range(1 << m):
            if s >> i & 1: A[s] ^= A[s ^ (1 << i)]
    deg = max((bin(s).count("1") for s in range(1 << m) if A[s]), default=0)
    terms = [bin(s_).count("1") for s_ in range(1 << m) if A[s_]]
    quad = [[s_ for s_ in range(1 << m) if A[s_] and bin(s_).count("1") == 2]]
    Bm = np.zeros((m, m), dtype=np.int64)
    for s_ in quad[0]:
        i, j = [k for k in range(m) if s_ >> k & 1]
        Bm[i, j] = Bm[j, i] = 1
    import sympy
    rk = len(sympy.Matrix(Bm.tolist()).rref(iszerofunc=lambda x: x % 2 == 0)[1]) if False else None
    print("d", d, "place", ptag, "m", m, "T ones", int(T.sum()), "verify bad", bad, "ANF degree", deg, "nterms", int(A.sum()))
    print("   ANF monomials (bit masks):", [bin(s_) for s_ in range(1 << m) if A[s_]][:40])
