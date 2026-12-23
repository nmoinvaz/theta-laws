import sys, time
sys.path.insert(0, "/home/sprite/w46/laws")
import numpy as np
import inert_kappa as KK
import inert_kappa_field as KF
d = int(sys.argv[1])
t0 = time.time()
c = KF.swinit(d)
print("init", time.time() - t0)
qs = KK.qlist(d, 1, 3000)
t0 = time.time()
rows = KF.spin_job(qs)
print(len(rows), "rows", (time.time() - t0) / len(rows))
for r in rows:
    tt = KF.sum(0 for _ in [])  if False else 0
    assert r["tb"] == (sum(int(t["T"][KF.bits_int(chi)]) for t, chi in zip(c["tabs"], r["chi"])) + r["phir"]) % 2 == r["N"][2], r["q"]
    for v in r.get("alt", []) + r.get("any", []):
        assert v["N2"] == v["direct"] == v["tab"] == v["tab_b"], (r["q"], v)
print("ok", sum(len(r.get("any", [])) for r in rows), "mixed-sign generators; real terms nonzero:", sum(v["real"] for r in rows for v in r.get("any", [])))
# ramified odd / split odd formulas
bad = 0
for r in rows:
    pass
print(rows[0]["sg"], rows[0]["phi"])
