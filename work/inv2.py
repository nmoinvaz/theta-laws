import sys, time
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa_field as KF
for d in [int(x) for x in sys.argv[1:]]:
    t = time.time(); c = KF.dwinit(d)
    inv = KF.invariants(c)
    print("d", d, round(time.time() - t))
    for k, v in inv.items(): print("  ", k, v)
