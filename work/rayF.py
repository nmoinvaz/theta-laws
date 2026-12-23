import sys, json, itertools, time
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_256_q import fixed_field
from ray import f2_consistent
from collections import defaultdict
def loadk(d):
    out = {}
    for line in open(f"/home/sprite/w20/work/kdata_{d}.jsonl"):
        r = json.loads(line); out[r["q"]] = int(r["r"][2] == 2)
    return out
def main(d, a, b, qmax, k=2):
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    D = fixed_field(pari, d)
    F = D["F"]
    ks = {q: v for q, v in loadk(d).items() if q <= qmax}
    mod = pari(2) ** a * pari(d) ** b
    bnr = pari.bnrinit(F, [mod, [1, 1]], 1)
    cyc = [int(c) for c in bnr.bnr_get_cyc()] if hasattr(bnr, "bnr_get_cyc") else [int(c) for c in bnr[4][1]]
    ev = [i for i, c in enumerate(cyc) if c % 2 == 0]
    feats = {}
    for q in ks:
        prs = pari.idealprimedec(F, q)
        prs = sorted(prs, key=lambda p: int(p[3]))
        v = []
        for p in prs:
            c = pari.bnrisprincipal(bnr, p, 0)
            v.append([int(c[i]) % k for i in ev])
        feats[q] = v
    return cyc, ev, feats, ks
if __name__ == "__main__":
    d, a, b, qmax = map(int, sys.argv[1:5])
    cyc, ev, feats, ks = main(d, a, b, qmax)
    qs = sorted(ks)
    rows = [[x for v in feats[q] for x in v] + [1] for q in qs]
    ok = f2_consistent(rows, [ks[q] for q in qs])
    print(d, a, b, "cyc", cyc, "nfeat", len(rows[0]), "npts", len(qs), "linear consistent:", ok)
