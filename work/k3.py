import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_weighted import CURVES
from kload import loadk
from collections import defaultdict
def f2_consistent(rows, rhs):
    n = len(rows[0]); piv = {}
    for r, y in zip(rows, rhs):
        v = int("".join(map(str, r)) + str(y), 2)
        for bit in range(n, 0, -1):
            if (v >> bit) & 1:
                if bit in piv: v ^= piv[bit]
                else: piv[bit] = v; break
        else:
            if v & 1: return False
    return True
def setup(pari, d):
    E = pari.ellinit(CURVES[d]); a4, a6 = -27 * int(E[9]), -54 * int(E[10])
    pol = pari(f"t^3 + ({a4})*t + ({a6})")
    comp = pari.polcompositum(pol, pari(f"t^2 + {d}"))[0]
    K3 = pari.bnfinit(pari.polredbest(comp), 1)
    S = [pr for p in (2, d) for pr in pari.idealprimedec(K3, p)]
    su = pari.bnfsunit(K3, S)
    gens = [pari.nfbasistoalg(K3, g) for g in su[0]] + [pari.nfbasistoalg(K3, u) for u in K3.bnf_get_fu()] + [pari.nfbasistoalg(K3, pari.nfalgtobasis(K3, -1))]
    return K3, gens
if __name__ == "__main__":
    d, qmax = int(sys.argv[1]), int(sys.argv[2])
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    K3, gens = setup(pari, d)
    print(d, "class group", K3.bnf_get_cyc(), "gens", len(gens), flush=True)
    ks = loadk(d, qmax); qs = sorted(ks)
    feats = {}
    for q in qs:
        prs = sorted(pari.idealprimedec(K3, q), key=lambda p: int(p[3]))
        assert len(prs) == 3 and all(int(p[3]) == 2 for p in prs), (q, [(int(p[2]), int(p[3])) for p in prs])
        feats[q] = [[int(not pari.issquare(pari.nfmodpr(K3, g, pari.nfmodprinit(K3, p)))) for g in gens] for p in prs]
    json.dump({"qs": qs, "f": [feats[q] for q in qs]}, open(f"/home/sprite/w20/work/k3_{d}.json", "w"))
    y = [ks[q] for q in qs]
    n = len(gens)
    def test(name, fn):
        rows = [fn(feats[q]) + [1] for q in qs]
        print(d, len(qs), name, len(rows[0]), f2_consistent(rows, y), flush=True)
    test("linear 3x", lambda f: f[0] + f[1] + f[2])
    test("quad", lambda f: [a & b for a, b in itertools.combinations(f[0] + f[1] + f[2], 2)] + f[0] + f[1] + f[2])
