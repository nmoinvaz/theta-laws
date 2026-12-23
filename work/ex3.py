import sys
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF
d = int(sys.argv[1])
c = KF.dwinit(d)
pari, Lb, en = c["pari"], c["Lb"], c["en"]
lprs = c["lprs"]
print("primes of L over 2,d:", [(int(p[0]), int(p[2]), int(p[3])) for p in lprs])
dprs = [p for p in lprs if int(p[0]) == d]
def info(x):
    out = []
    for p in dprs:
        v = int(pari.nfeltval(Lb, x, p))
        # unit part: nonsquare? use nfislocalpower on x / pi^v? use hilbert with a unit nonsquare and uniformizer
        out.append(v % 2)
    return out
# local square classes: encode by Hilbert symbols against a set
for m in sorted(c["lelts"]):
    e = c["lelts"][m]
    if int(pari.nfeltsign(Lb, e)[0]) < 0: continue
    if not pari.issquare(pari.norm(pari.Mod(e, en.Lpol))): continue
    print(m, "val parity at d-primes", info(e), "locsq at d primes", [int(pari.nfislocalpower(Lb, p, e, 2)) for p in dprs],
          "at 2", [int(pari.nfislocalpower(Lb, p, e, 2)) for p in lprs if int(p[0]) == 2])
print("xiE class", KF.lclass(c, c["xiE"]))
