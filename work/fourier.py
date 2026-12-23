import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/work")
import numpy as np
from kload import loadk
def scan(cyc, classes, y, label, top=5):
    """classes: array (N, r) of coordinates; characters indexed by a in prod Z/cyc_i"""
    N = len(y); sgn = (-1.0) ** np.array(y)
    cls = np.array(classes)
    best = []
    # enumerate characters via np.ndindex in chunks
    grids = [np.arange(c) for c in cyc]
    tot = int(np.prod(cyc))
    if tot > 3_000_000:
        print(label, "group too big", tot); return
    idx = np.indices(cyc).reshape(len(cyc), -1).T  # tot x r
    # phase = sum a_i c_i / cyc_i
    S = np.zeros(tot, dtype=complex)
    for n in range(N):
        ph = (idx * cls[n] / np.array(cyc)).sum(axis=1)
        S += sgn[n] * np.exp(2j * np.pi * ph)
    A = np.abs(S) / N
    order = np.argsort(-A)
    # exclude trivial character
    out = [(round(float(A[i]), 3), tuple(int(x) for x in idx[i])) for i in order[:top]]
    print(label, "N", N, "group", tot, "top |coef|", out, "noise ~", round(1 / N ** .5, 3), flush=True)
if __name__ == "__main__":
    d = int(sys.argv[1]); f = sys.argv[2]
    dat = json.load(open(f))
    ks = loadk(d); qs = [q for q in dat["qs"] if q in ks]; pos = {q: i for i, q in enumerate(dat["qs"])}
    y = [ks[q] for q in qs]
    cyc = dat["cyc"]
    cl = [dat["cl"][pos[q]] for q in qs]
    if "k3b" in f:
        scan(cyc, [c[0] for c in cl], y, "P1")
        scan(cyc, [[(a + b) % m for a, b, m in zip(c[1][0], c[1][1], cyc)] for c in cl], y, "P2+P3 (product)")
        scan(cyc, [c[1][0] for c in cl], y, "P2 first (arbitrary)")
