import sys, time, cProfile, pstats
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa as KK
import inert_kappa_field as KF
d = int(sys.argv[1])
t = time.time(); c = KF.dwinit(d); print("setup", time.time() - t)
qs = [q for q in KK.qlist(d, 1000, 4000) if KK.eligible(c, q)][:6]
t = time.time(); KF.norm_rows(c); print("norm_rows", time.time() - t)
pr = cProfile.Profile(); pr.enable()
t = time.time(); out = KF.defect_job(qs); print("6 q", time.time() - t)
pr.disable()
pstats.Stats(pr).sort_stats("cumulative").print_stats(14)
