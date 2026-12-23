import sys
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF
c = KF.nwinit(int(sys.argv[1]))
print(c["unit_of"], c["upos"], "Zeven", c["Zeven"])
for e in [0]+c["upos"]:
    print(e, KF.lclass(c, KF.rel_norm(c, c["sgn_elts"][e])), end="; ")
print()
