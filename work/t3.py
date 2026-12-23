import sys, traceback
sys.path.insert(0, "/home/sprite/w29/laws")
import inert_kappa as IK
import inert_base as B
import cypari2
c = IK.init(11)
pari = c["pari"]; en = c["en"]
q = 13
en_, T, tab, e, x, fld, sol = IK.solve_q(c, q)
hv = IK.fast_halves(en, c["PE"], q, 1)
print(hv)
d1 = [p for p in pari.idealprimedec(fld["F"], q) if int(p[3]) == 1]
d2 = [p for p in pari.idealprimedec(fld["F"], q) if int(p[3]) == 2]
xi = tab[e][0]
from inert_256_fit import same_class
xip = pari.lift(pari.Mod(hv["den"] * (hv["X"] - pari("t")), en.Lpol))
wsq = pari.lift(pari.Mod(xi, en.Lpol) / pari.Mod(xip, en.Lpol))
print("wsq", wsq)
wl = pari.lift(pari.nfroots(en.Lnf, pari("x") ** 2 - wsq)[0])
print("wl", wl)
for h in hv["halves"]:
    try:
        print([B.eps_at(en, fld, xi, p, h, hv, wl) for p in d1], [B.eps_at(en, fld, xi, p, h, hv, wl) for p in d2])
    except Exception:
        traceback.print_exc()
