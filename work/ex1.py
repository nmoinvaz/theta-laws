import sys
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF
import numpy as np
d = int(sys.argv[1])
c = KF.dwinit(d)
pari, Lb, en = c["pari"], c["Lb"], c["en"]
print("Lpol", en.Lpol, "xiE", c["xiE"], "class", KF.lclass(c, c["xiE"]))
print("lb", list(c["lb"]))
# norm to Q of each class: square?
for m, e in c["lelts"].items():
    n = pari.norm(pari.Mod(e, en.Lpol))
    sq = bool(pari.issquare(n))
    print(m, "N_{L/Q} square:", sq, "N=", pari.factor(n) if n != 0 else n, "sign real:", int(pari.nfeltsign(Lb, e)[0]))
