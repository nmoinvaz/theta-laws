import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_256_q import fixed_field
from lin import loadk
def mutual(pari, F, prs, cache):
    gens = []
    for p in prs:
        g = pari.nfbasistoalg(F, pari.bnfisprincipal(F, p, 1)[1])
        gens.append(g)
    mp = [pari.nfmodprinit(F, p) for p in prs]
    out = {}
    for a, b in itertools.permutations(range(4), 2):
        out[(a, b)] = int(not pari.issquare(pari.nfmodpr(F, gens[a], mp[b])))
    return out
if __name__ == "__main__":
    d, qmax = int(sys.argv[1]), int(sys.argv[2])
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    D = fixed_field(pari, d); F = D["F"]
    ks = loadk(d, qmax); qs = sorted(ks)
    res = {}
    for q in qs:
        prs = sorted(pari.idealprimedec(F, q), key=lambda p: int(p[3]))
        m = mutual(pari, F, prs, {})
        res[q] = [m[k] for k in sorted(m)]
    json.dump({"qs": qs, "mut": [res[q] for q in qs]}, open(f"/home/sprite/w20/work/mut_{d}.json", "w"))
    print("done", len(qs))
