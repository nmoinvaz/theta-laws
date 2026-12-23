import sys, random
sys.path.insert(0, "/home/sprite/w46/laws")
import inert_kappa_field as KF
d = int(sys.argv[1])
c = KF.nwinit(d)
pari, F, Lb, R = c["pari"], c["F"], c["Lb"], c["R"]
xiE = c["xiE"]; pol = F.nf_get_pol()
rng = random.Random(17)
ZK = list(F.nf_get_zk())
def rnd(): return pari.lift(sum(rng.randint(-9, 9) * ZK[i] for i in range(6)))
def tr(g): return pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, g)))
def nm(g): return pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))
def mul(a, b): return pari.lift(pari.Mod(a * b, pol))
def sig(g):
    return pari.lift(pari.rnfeltreltoabs(R, pari.conj(pari.rnfeltabstorel(R, g))) ) if False else None
def phi(g, pr): return int(pari.nfhilbert(Lb, tr(g), -xiE * nm(g), pr) == -1)
def sigma(g):
    # sigma(g) = Tr(g) - g
    return pari.lift(pari.Mod(tr(g).subst("t", c["theta"]) - g, pol)) if False else None
th = c["theta"]
def Lto(x): return pari.lift(pari.Mod(pari.subst(x, "t", th), pol))
def sigma(g): return pari.lift(Lto(tr(g)) - g)
def over(W, pr):
    return int(W[0]) == int(pr[0]) and int(pari.nfeltval(F, pari.lift(pari.subst(pari.lift(pari.nfbasistoalg(Lb, pr[1])), "t", th)), W)) > 0
tot = {}
for it in range(150):
    g, h = rnd(), rnd()
    if g == 0 or h == 0 or tr(g) == 0 or tr(h) == 0 or tr(mul(g, h)) == 0: continue
    for pr in c["lprs"]:
        Ws = [W for W in c["fprs"] if over(W, pr)]
        lhs = (phi(mul(g, h), pr) + phi(g, pr) + phi(h, pr)) % 2
        sh = sigma(h)
        rhs = sum(int(pari.nfhilbert(F, g, sh, W) == -1) for W in Ws) % 2
        t = tot.setdefault((int(pr[0]), int(pr[2])), [0, 0]); t[0] += 1; t[1] += (lhs != rhs)
print("d", d, "polarization of phi vs (g, sigma h): (count, mismatches)", tot)
