import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_weighted import CURVES
from ray import f2_consistent
from feat import pe_levels
pari = cypari2.Pari(); pari.allocatemem(10**9)

def loadk(d, qmax):
    out = {}
    for line in open(f"/home/sprite/w20/work/kdata_{d}.jsonl"):
        r = json.loads(line)
        if r["q"] <= qmax: out[r["q"]] = int(r["r"][2] == 2)
    return out

def Lbnf(d):
    E = pari.ellinit(CURVES[d]); a4, a6 = -27 * int(E[9]), -54 * int(E[10])
    return pari.bnfinit(pari(f"t^3 + ({a4})*t + ({a6})"), 1)

def ray_bits(bnf, qs, a, b, d, k=2):
    mod = pari(2) ** a * pari(d) ** b
    bnr = pari.bnrinit(bnf, [mod, [1]], 1)
    cyc = [int(c) for c in bnr[4][1]]
    out = {}
    for q in qs:
        prs = sorted(pari.idealprimedec(bnf, q), key=lambda p: int(p[3]))
        out[q] = [[int(x) % k for x in pari.bnrisprincipal(bnr, p, 0)] for p in prs]
    return cyc, out

def onehot(vals):
    keys = sorted(set(vals.values()))
    return {q: [int(vals[q] == k) for k in keys] for q in vals}

if __name__ == "__main__":
    d, qmax = int(sys.argv[1]), int(sys.argv[2])
    ks = loadk(d, qmax); qs = sorted(ks)
    lv = pe_levels(d, qs)
    bnf = Lbnf(d)
    G = {}
    G["q8"] = onehot({q: q % 8 for q in qs})
    G["lev"] = onehot({q: lv[q] for q in qs})
    for a, b in ((3, 1), (5, 1), (6, 1)):
        cyc, rb = ray_bits(bnf, qs, a, b, d)
        ev = [i for i, c in enumerate(cyc) if c % 2 == 0]
        G[f"q1_{a}{b}"] = {q: [rb[q][0][i] for i in ev] for q in qs}
        G[f"q2_{a}{b}"] = {q: [rb[q][1][i] for i in ev] for q in qs}
    y = [ks[q] for q in qs]
    def test(names):
        rows = [[x for n in names for x in G[n][q]] + [1] for q in qs]
        return f2_consistent(rows, y), len(rows[0])
    for names in [["q8"], ["q8", "lev"], ["q1_51"], ["q1_51", "q2_51"], ["q8", "lev", "q1_51"], ["q8", "lev", "q1_51", "q2_51"],
                  ["q8", "lev", "q1_61", "q2_61"]]:
        print(d, len(qs), names, test(names), flush=True)
