import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from feat2 import Lsetup, root_mod, leg, pari
from feat import pe_levels
from ray import f2_consistent
from lin import loadk, onehot

def quartic(a, q):
    """a^((q-1)/4) mod q when q = 1 mod 4 and a a square: 0 if 1, 1 if -1; 0 otherwise"""
    if q % 4 != 1 or pow(a % q, (q - 1) // 2, q) != 1: return 0
    return int(pow(a % q, (q - 1) // 4, q) != 1)

def build(d, qmax):
    ks = loadk(d, qmax); qs = sorted(ks)
    pol, gens = Lsetup(d)
    lv = pe_levels(d, qs)
    sf = json.load(open(f"/home/sprite/w20/work/symF_{d}.json"))
    symF = {q: f for q, f in zip(sf["qs"], sf["feats"])}
    qs = [q for q in qs if q in symF]
    G = {"q8": onehot({q: q % 8 for q in qs}), "lev": onehot({q: lv[q] for q in qs}),
         "q16": onehot({q: q % 16 for q in qs})}
    L = {}; Q4 = {}
    for q in qs:
        r = root_mod(pol, q)
        vals = [int(pari.lift(pari.subst(g, "t", pari.Mod(r, q)))) for g in gens]
        L[q] = [leg(v, q) for v in vals]
        Q4[q] = [quartic(v, q) for v in vals]
    G["Lq"] = L; G["Lq4"] = Q4
    G["symF"] = {q: [x for v in symF[q] for x in v] for q in qs}
    G["symF_lo"] = {q: [x for v in symF[q][:2] for x in v] for q in qs}
    G["symF_hi"] = {q: [x for v in symF[q][2:] for x in v] for q in qs}
    return qs, ks, G

if __name__ == "__main__":
    d, qmax = int(sys.argv[1]), int(sys.argv[2])
    qs, ks, G = build(d, qmax)
    y = [ks[q] for q in qs]
    def test(names):
        rows = [[x for n in names for x in G[n][q]] + [1] for q in qs]
        return f2_consistent(rows, y), len(rows[0])
    for names in (["q8", "lev", "Lq", "Lq4"], ["q8", "lev", "Lq", "Lq4", "symF"], ["q16", "lev", "Lq", "Lq4", "symF"],
                  ["q8", "lev", "symF_lo", "Lq"], ["q8", "lev", "symF_hi", "Lq"], ["q8", "lev", "symF", "Lq", "Lq4"]):
        print(d, len(qs), names, test(names), flush=True)
