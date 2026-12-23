import sys, random
sys.path.insert(0, "/home/sprite/w46/laws")
import inert_kappa_field as KF
d = int(sys.argv[1])
c = KF.nwinit(d)
pari, F, Lb, R = c["pari"], c["F"], c["Lb"], c["R"]
xiE = c["xiE"]
pol = F.nf_get_pol()
lprs = c["lprs"]
fprs = c["fprs"]
def tr(g): return pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, g)))
def nm(g): return pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))
def phi(g, pr):
    return int(pari.nfhilbert(Lb, tr(g), -xiE * nm(g), pr))
rng = random.Random(5)
def rnd(k=6):
    return sum(rng.randint(-20, 20) * pari("x") ** i for i in range(k))
def val_ok(g):
    return all(int(pari.nfeltval(F, g, W)) == 0 for W in fprs)
def mul(a, b): return pari.lift(pari.Mod(a * b, pol))
tot = {}
for it in range(400):
    g = rnd(); h = rnd()
    if g == 0 or h == 0 or not val_ok(g) or not val_ok(h): continue
    g2 = mul(g, mul(h, h))
    for pr in lprs:
        key = (int(pr[0]), int(pr[2]))
        a, b = phi(g, pr), phi(g2, pr)
        t = tot.setdefault(key, [0, 0]); t[0] += 1; t[1] += (a != b)
print("d", d, "invariance under h^2 (count, changed):", tot)
# F primes
print("F primes over 2,d: (p, e, f)", [(int(W[0]), int(W[2]), int(W[3])) for W in fprs])
