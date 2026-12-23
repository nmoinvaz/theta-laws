import sys
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa as KK
import inert_kappa_field as KF
import itertools
d = int(sys.argv[1])
c = KF.winit(d)
pari, F, en, Lb = c["pari"], c["F"], c["en"], c["Lb"]
print("d", d)
for p in (2, d):
    print(" primes of F over", p, [(int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(F, p)], " of L:", [(int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(Lb, p)])
print(" r1,r2 of F", c["r1"], "units", len(c["units"]), "ncols", [("leg" if x[0]=="leg" else "hil", int(x[1][0]), int(x[1][3])) for x in c["ncols"]])
print(" |F(S0,2)| basis", len(c["fb"]), " |L(S0,2)| basis", len(c["lb"]))
R = None
