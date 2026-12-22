"""Step 1, own code: Selmer subgroup of L^x/sq of E^(-m) at several m per class at 2, cell I=s=0. usage: step1_indep.py d"""
import sys, itertools, random, collections
import cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
d = int(sys.argv[1])
CUR = {43: [0,0,1,-860,9707], 163: [0,0,1,-2174420,1234136692]}
E = pari.ellinit(CUR[d]); a4 = -27*int(E[9]); a6 = -54*int(E[10])
Lpol = pari(f"t^3 + ({a4})*t + ({a6})"); Lnf = pari.nfinit(Lpol); Lb = pari.bnfinit(Lpol, 1)
mul = lambda u, v: pari.lift(pari.Mod(u*v, Lpol))
S = [pr for p in (2, d) for pr in pari.idealprimedec(Lb, p)]
gens = [pari.lift(pari.nfbasistoalg(Lb, u)) for u in pari.bnfsunit(Lb, S)[0]] + [pari.lift(pari.nfbasistoalg(Lb, u)) for u in Lb.bnf_get_fu()] + [pari.lift(Lb.bnf_get_tu()[1])]
sel = []
for r in range(1, len(gens)+1):
    for sub in itertools.combinations(gens, r):
        u = pari(1)
        for g in sub: u = mul(u, g)
        if pari.issquare(pari.norm(pari.Mod(u, Lpol))): sel.append(u)
def locsq(u, v): return all(int(pari.nfislocalpower(Lb, pr, u, 2)) for pr in pari.idealprimedec(Lb, v))
def real_pos(u): return all(pari.real(pari.subst(u, "t", x)) > 0 for x in pari.polroots(Lpol) if abs(pari.imag(x)) < 1e-20)
def span_has(gens, u, v):
    for r in range(len(gens)+1):
        for sub in itertools.combinations(gens, r):
            g = u
            for x in sub: g = mul(g, x)
            if locsq(g, v): return True
    return False
def image(D, v, rng):
    f = pari(f"x^3 + ({a4*D*D})*x + ({a6*D**3})")
    nroots = len(pari.polrootspadic(f, v, 30)); want = {0: 0, 1: 1, 3: 2}[nroots] + (1 if v == 2 else 0)
    gens = []
    for _ in range(400000):
        if len(gens) == want: break
        x = pari(rng.randint(-v**6, v**6)) * pari(v)**(2*rng.randint(-3, 3))
        if rng.random() < 0.5: x = x + rng.randint(-50, 50)
        if rng.random() < 0.3: x = x * v
        fx = pari.subst(f, "x", x)
        if fx == 0 or not int(pari.issquare(fx + pari(f"O({v}^40)"))): continue
        u = pari.lift(pari.Mod(x - D*pari("t"), Lpol))
        if not span_has(gens, u, v): gens.append(u)
    assert len(gens) == want
    return gens
rng = random.Random(11)
cls = collections.defaultdict(list)
for m in range(3, 3000):
    if m % d == 0 or m % 8 == 0 or not int(pari.isfundamental(-m)): continue
    n = m if m % 2 else m // 4
    if all(int(pari.kronecker(-d, int(p))) == 1 and int(pari.ellap(E, int(p))) % 2 == 1 for p in pari.factor(n)[0]):
        cls[("m", m % 8) if m % 2 else ("4n", (m//4) % 8)].append(m)
er = pari.ellrankinit(E)
for k in sorted(cls, key=str):
    ms = cls[k][:4] + cls[k][-2:]
    for m in ms:
        D = -m
        W = {v: image(D, v, rng) for v in (2, d)}
        Sg = [u for u in sel if real_pos(u) and all(span_has(W[v], u, v) for v in W)]
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
        print(k, "m =", m, "nonzero Selmer classes", len(Sg), "of", len(sel), "; ellrank", [int(x) for x in r[:3]], "C =", int(r[1]) + int(r[2]), flush=True)
