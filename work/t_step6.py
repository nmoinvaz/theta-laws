"""Step 6, independent of laws/: F(sqrt(alpha)) from P_d alone, then the properties the proof claims.
usage: python t_step6.py d [nprimes]"""
import sys, itertools, time
import cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
d = int(sys.argv[1]); NP = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
CUR = {43: [0,0,1,-860,9707], 163: [0,0,1,-2174420,1234136692]}
M0 = {43: 11, 163: 43}
PD = {43: "x^12 - 4*x^11 + 4*x^10 + 4*x^9 + 4*x^8 - 98*x^7 + 320*x^6 - 570*x^5 + 662*x^4 - 452*x^3 + 270*x^2 - 368*x + 262",
      163: "x^12 - 20*x^10 + 196*x^8 - 2224*x^6 - 3312*x^4 - 688*x^2 + 400"}
P = pari(PD[d])
E = pari.ellinit(CUR[d]); a4 = -27*int(E[9]); a6 = -54*int(E[10])
Lpol = pari(f"t^3 + ({a4})*t + ({a6})")
Lnf = pari.nfinit(Lpol); Lb = pari.bnfinit(Lpol, 1)
m0 = M0[d]
Et = pari.ellinit([0,0,0,a4*m0*m0, -a6*m0**3])
rk = pari.ellrank(Et)
pts = list(rk[3])
mul = lambda u, v: pari.lift(pari.Mod(u*v, Lpol))
def issq_L(u):
    return len(pari.nffactor(Lnf, pari("y")**2 - u)[0]) == 2
S = [pr for q in (2, d) for pr in pari.idealprimedec(Lb, q)]
gens = [pari.lift(pari.nfbasistoalg(Lb, u)) for u in pari.bnfsunit(Lb, S)[0]] + \
       [pari.lift(pari.nfbasistoalg(Lb, u)) for u in Lb.bnf_get_fu()] + [pari.lift(Lb.bnf_get_tu()[1])]
sel = []
for r in range(1, len(gens)+1):
    for sub in itertools.combinations(gens, r):
        u = pari(1)
        for g in sub: u = mul(u, g)
        if pari.issquare(pari.norm(pari.Mod(u, Lpol))): sel.append(u)
print(f"d={d}: L(S,2) rank {len(gens)}, {len(sel)} nonzero classes with square norm; ellrank E^(-{m0}) {[int(x) for x in rk[:3]]}, {len(pts)} points")
cls = lambda u: [i for i, s in enumerate(sel) if issq_L(mul(u, s))]
for i, Pt in enumerate(pts):
    x = Pt[0]; u = pari.lift(pari.Mod(pari.denominator(x)*(x + m0*pari("t")), Lpol))
    print("  point", i, "has class sel index", cls(u))
Fp_all = {}
for ci, xi in enumerate(sel):
    eq = pari.rnfequation(Lb, pari("x")**2 - xi, 1)
    absp = eq[0]
    red = pari.polredabs(absp)
    subs = pari.nfsubfields(P, 6)
    hit = [s for s in subs if pari.nfisisom(s[0], red)]
    print(f"  F_{ci}=L(sqrt sel[{ci}]): in Q[x]/P_d as a sextic subfield: {bool(hit)}")
    if hit: Fp_all[ci] = (absp, eq)
if not Fp_all: sys.exit("no F found")
for ci, (absp, eq) in Fp_all.items():
    Fy = pari.subst(absp, "x", "y")
    Fb = pari.bnfinit(Fy, 1); Fnf = pari.nfinit(Fy)
    fac = pari.nffactor(Fnf, P)[0]
    degs = sorted(int(pari.poldegree(f, "x")) for f in fac)
    print(f"  over F_{ci}: P_d factors with x-degrees {degs}")
    quads = [f for f in fac if int(pari.poldegree(f, "x")) == 2]
    print("  quadratic factors:", len(quads))
    # alpha = discriminant of a quadratic factor (a^2-4b), as an element of F in variable y
    q = quads[0]
    a_, b_, c_ = [pari.polcoeff(q, i, "x") for i in (1, 0)][::-1] + [pari.polcoeff(q, 2, "x")] if False else (pari.polcoeff(q, 1, "x"), pari.polcoeff(q, 0, "x"), pari.polcoeff(q, 2, "x"))
    alpha = pari.lift(pari.Mod(pari.lift(a_)**2 - 4*pari.lift(b_)*pari.lift(c_), Fy))
    # make alpha integral and squarefree-ish: just keep, test valuation parity
    fa = pari.idealfactor(Fnf, alpha)
    odd = sorted({int(pari.idealnorm(Fnf, fa[0][i])) for i in range(len(fa[0])) if int(fa[1][i]) % 2})
    print("  norms of primes with odd valuation in (alpha):", odd)
    # relative discriminant of F(sqrt alpha)/F
    rel = pari("z")**2 - pari.subst(alpha, "y", "w")
    Fw = pari.nfinit(pari.subst(Fy, "y", "w"))
    rd = pari.rnfdisc(Fw, rel)
    print("  relative discriminant ideal norm of F(sqrt alpha)/F:", pari.factor(pari.idealnorm(Fw, rd[0])))
    # real places ramified?
    print("  signs of alpha at real places of F:", [int(pari.sign(pari.real(pari.subst(alpha, "y", r)))) for r in pari.polroots(Fy) if abs(pari.imag(r)) < 1e-30])
    # N_{F/L}(alpha): use rnf
    R = pari.rnfinit(Lb, pari("x")**2 - sel[ci])
    # R.polabs equals eq[0]? check
    same_abs = (R[10][0] if False else None)
    ab = pari.rnfeltabstorel(R, pari.Mod(pari.subst(alpha, "y", "x"), absp)) if True else None
    na = pari.rnfeltnorm(R, pari.rnfeltabstorel(R, pari.Mod(pari.subst(alpha, "y", "x"), absp)))
    na = pari.lift(na)
    print("  N_{F/L}(alpha) class index in sel:", cls(na), " (xi1 index =", ci, ")")
    # 1000 primes of the cell
    E = pari.ellinit(CUR[d])
    bad = tot = 0; stats = {}
    p = 2
    while tot < NP:
        p = int(pari.nextprime(p+1))
        if p == d or int(pari.kronecker(-d, p)) != 1 or int(pari.ellap(E, p)) % 2 == 0: continue
        degs = sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0])
        if p in (2,):
            continue
        pat = "3333" if degs == [3,3,3,3] else ("66" if degs == [6,6] else str(degs))
        # factor of p in F(sqrt alpha) via alpha at primes of F over p
        decF = pari.idealprimedec(Fnf, p)
        if len(decF) != 2 or any(int(pr[3]) != 3 for pr in decF): stats[("Fdec", str([ (int(pr[2]),int(pr[3])) for pr in decF]))] = stats.get(("Fdec", "x"), 0)+1; tot += 1; bad += 1; continue
        sy = []
        for pr in decF:
            if pari.idealval(Fnf, alpha, pr) != 0:
                sy.append(None); continue
            mp = pari.nfmodprinit(Fnf, pr)
            sy.append(0 if pari.issquare(pari.nfmodpr(Fnf, alpha, mp)) else 1)
        if None in sy: stats[("val", p)] = 1; tot += 1; bad += 1; continue
        pred = "3333" if sy == [0, 0] else ("66" if sy == [1, 1] else "mixed")
        stats[(pat, pred)] = stats.get((pat, pred), 0) + 1
        tot += 1
        if pat != pred: bad += 1
    print(f"  {tot} cell primes up to {p}: (P_d pattern, F(sqrt alpha) pattern) counts {stats}; mismatches {bad}")
