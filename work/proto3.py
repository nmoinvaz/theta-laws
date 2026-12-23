import sys
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa_field as KF
d=43
c = KF.winit(d)
pari, Lb, en = c["pari"], c["Lb"], c["en"]
print(Lb.nf_get_pol(), en.Lpol, pari.type(c["xiE"]), c["xiE"])
S0 = [pr for p in (2, d) for pr in pari.idealprimedec(Lb, p)]
U = pari.bnfunits(Lb, S0)
print(U)
x = c["xiE"]
print(pari.bnfisunit(Lb, x, U))
