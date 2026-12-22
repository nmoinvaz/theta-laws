import sys, pickle
import cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
d, q, i1 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
Lpol, sel = pickle.load(open(f"sel_{d}_{q}.pkl", "rb"))
x, els, Fpol_s, beta_s = pickle.load(open(f"fit_{d}_{q}.pkl", "rb"))
Lb = pari.bnfinit(Lpol, 1); Lnf = pari.nfinit(Lpol)
mul = lambda u, v: pari.lift(pari.Mod(u*v, Lpol))
issq = lambda u: len(pari.nffactor(Lnf, pari("y")**2 - u)[0]) == 2
xi1 = sel[i1]
eq = pari.rnfequation(Lb, pari("x")**2 - xi1, 1); Fpol = eq[0]
assert str(Fpol) == Fpol_s
beta = pari(beta_s)
R = pari.rnfinit(Lb, pari("x")**2 - xi1)
nb = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, pari.Mod(beta, Fpol))))
print("N_{F/L}(beta) class among sel (index):", [i for i, s in enumerate(sel) if issq(mul(nb, s))], "(xi1 index", i1, "); trivial?", issq(nb))
Fy = pari.subst(Fpol, "x", "y"); Fnf = pari.nfinit(Fy)
bb = pari.subst(beta, "x", "y")
fa = pari.idealfactor(Fnf, bb)
print("primes of F with odd v(beta): norms", sorted({int(pari.idealnorm(Fnf, fa[0][i])) for i in range(len(fa[0])) if int(fa[1][i]) % 2}))
Fw = Fnf
rel = pari("x")**2 - bb
rd = pari.rnfdisc(Fw, rel)
print("rel disc F(sqrt beta)/F: norm", pari.factor(pari.idealnorm(Fw, rd[0])))
pol12 = pari.polredabs(pari.rnfequation(Fw, rel))
print("degree-12 polynomial of F(sqrt beta):", pol12)
