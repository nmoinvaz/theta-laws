import sys, json, itertools
import cypari2
sys.path.insert(0, "/home/sprite/w20/laws")
from inert_weighted import CURVES
from collections import defaultdict

pari = cypari2.Pari(); pari.allocatemem(10**9)
def Lfield(d):
    E = pari.ellinit(CURVES[d])
    a4, a6 = -27 * int(E[9]), -54 * int(E[10])
    return pari.bnfinit(pari(f"t^3 + ({a4})*t + ({a6})"), 1)

def load(d, f="k5000"):
    D = json.load(open(f"/home/sprite/w20/work/{f}/kdata_{d}.json"))["data"]
    return {int(q): int(v[2] == 2) for q, v in D.items()}

def classes(bnf, ks, a, b, d, real=True):
    mod = pari(2) ** a * pari(d) ** b
    bnr = pari.bnrinit(bnf, [mod, [1]] if real else mod, 1)
    cyc = [int(c) for c in bnr.bnr_get_cyc()] if hasattr(bnr, "bnr_get_cyc") else [int(c) for c in bnr[4][1]]
    out = {}
    for q in ks:
        pr = [p for p in pari.idealprimedec(bnf, q) if int(p[3]) == 1][0]
        v = pari.bnrisprincipal(bnr, pr, 0)
        out[q] = [int(x) for x in v]
    return cyc, out

def f2_consistent(rows, rhs):
    # gaussian elimination mod 2 on bit ints
    n = len(rows[0]) if rows else 0
    piv = {}
    for r, y in zip(rows, rhs):
        v = int("".join(map(str, r)) + str(y), 2) if r else y
        mask = 1 << 0
        for bit in range(n, 0, -1):
            if (v >> bit) & 1:
                if bit in piv: v ^= piv[bit]
                else: piv[bit] = v; break
        else:
            if v & 1: return False
    return True
if __name__ == "__main__":
    d = int(sys.argv[1])
    bnf = Lfield(d)
    ks = load(d)
    for a in range(1, 7):
        for b in (0, 1, 2):
            cyc, cl = classes(bnf, ks, a, b, d)
            # features: coords mod 2 of each cyc factor
            ev = [i for i, c in enumerate(cyc) if c % 2 == 0]
            rows = [[cl[q][i] % 2 for i in ev] + [1] for q in ks]
            ok = f2_consistent(rows, [ks[q] for q in ks])
            # function of the class mod 2 (not nec. linear)
            fm = defaultdict(set)
            for q in ks: fm[tuple(cl[q][i] % 2 for i in ev)].add(ks[q])
            print(d, a, b, cyc, "lin", ok, "classes mod2", len(fm), "conflicts", sum(len(s) > 1 for s in fm.values()), flush=True)
