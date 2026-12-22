"""Selmer group (as a subgroup of L^x/sq) of E^(-m) for chosen m, own local-image code. usage: fit_sel2.py d q X"""
import sys, pickle, itertools, random, collections
import cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
d, q, X = map(int, sys.argv[1:4])
CUR = {11: [0,-1,1,-7,10], 19: [0,0,1,-38,90], 43: [0,0,1,-860,9707], 67: [0,0,1,-7370,243528], 163: [0,0,1,-2174420,1234136692]}
E = pari.ellinit(CUR[d]); a4 = -27*int(E[9]); a6 = -54*int(E[10])
Lpol = pari(f"t^3 + ({a4})*t + ({a6})"); Lnf = pari.nfinit(Lpol); Lb = pari.bnfinit(Lpol, 1)
Lp, sel = pickle.load(open(f"sel_{d}_{q}.pkl", "rb"))
mul = lambda u, v: pari.lift(pari.Mod(u*v, Lpol))
def locsq(u, v):
    return all(int(pari.nfislocalpower(Lb, pr, u, 2)) for pr in pari.idealprimedec(Lb, v))
def real_pos(u):
    return all(pari.real(pari.subst(u, "t", x)) > 0 for x in pari.polroots(Lpol) if abs(pari.imag(x)) < 1e-20)
def span_has(gens, u, v):
    for r in range(len(gens)+1):
        for sub in itertools.combinations(gens, r):
            g = u
            for x in sub: g = mul(g, x)
            if locsq(g, v): return True
    return False
def image(D, v, rng):
    f = pari(f"x^3 + ({a4*D*D})*x + ({a6*D**3})")
    nroots = len(pari.polrootspadic(f, v, 30))
    want = {0: 0, 1: 1, 3: 2}[nroots] + (1 if v == 2 else 0)
    gens = []
    for _ in range(400000):
        if len(gens) == want: break
        x = pari(rng.randint(-v**6, v**6)) * pari(v)**(2*rng.randint(-3, 3))
        if rng.random() < 0.5: x = x + rng.randint(-50, 50)
        if rng.random() < 0.3: x = x * v   # odd valuation too
        fx = pari.subst(f, "x", x)
        if fx == 0 or not int(pari.issquare(fx + pari(f"O({v}^40)"))): continue
        u = pari.lift(pari.Mod(x - D*pari("t"), Lpol))
        if not span_has(gens, u, v): gens.append(u)
    assert len(gens) == want, (D, v, len(gens), want)
    return gens
rows = pickle.load(open(f"fam_{d}_{q}_{X}.pkl", "rb"))
rng = random.Random(3)
reps = {}
for m, fa, r1, r2, s in rows:
    n = m // q if m % 2 else m // (4*q)
    c2 = ("m", m % 8) if m % 2 else ("4n", (m//4) % 8)
    reps.setdefault((c2, int(pari.kronecker(-n, q))), m)
out = {}
for key, m in sorted(reps.items(), key=str):
    D = -m
    W = {v: image(D, v, rng) for v in (2, d, q)}
    S = [u for u in sel if real_pos(u) and all(span_has(W[v], u, v) for v in W)]
    idx = sorted(i for i, u in enumerate(sel) if any(issq_ for issq_ in [len(pari.nffactor(Lnf, pari("y")**2 - mul(u, w))[0]) == 2 for w in S]))
    print(key, "m =", m, "image dims", {v: len(W[v]) for v in W}, "Selmer nonzero classes", len(S), "indices in sel", idx, flush=True)
    out[key] = idx
