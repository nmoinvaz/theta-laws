import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_256_q import fixed_field
from ray import f2_consistent
from lin import loadk, onehot

def sunit_basis(pari, F, d):
    S = [pr for p in (2, d) for pr in pari.idealprimedec(F, p)]
    su = pari.bnfsunit(F, S)
    gens = [pari.nfbasistoalg(F, g) for g in su[0]]
    units = [pari.nfbasistoalg(F, u) for u in F.bnf_get_fu()] if hasattr(F, "bnf_get_fu") else [pari.nfbasistoalg(F, u) for u in F[7][4]] if False else []
    return S, su

def quad_symbol(pari, F, e, pr, cache):
    key = str(pr[0]) + str(pr[1])
    if key not in cache:
        cache[key] = pari.nfmodprinit(F, pr)
    return int(not pari.issquare(pari.nfmodpr(F, e, cache[key])))

def main(d, qmax):
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    D = fixed_field(pari, d)
    F = D["F"]
    S = [pr for p in (2, d) for pr in pari.idealprimedec(F, p)]
    su = pari.bnfsunit(F, S)
    gens = [pari.nfbasistoalg(F, g) for g in su[0]]
    fu = F.bnf_get_fu()
    gens += [pari.nfbasistoalg(F, u) if False else pari.nfbasistoalg(F, pari.nfalgtobasis(F, u)) for u in fu]
    gens.append(pari.nfbasistoalg(F, pari.nfalgtobasis(F, -1)))
    print(d, "S-unit gens", len(gens), flush=True)
    ks = loadk(d, qmax); qs = sorted(ks)
    cache = {}
    feats = {}
    for q in qs:
        prs = sorted(pari.idealprimedec(F, q), key=lambda p: int(p[3]))
        feats[q] = [[quad_symbol(pari, F, g, pr, cache) for g in gens] for pr in prs]
    return qs, ks, feats, len(gens)

if __name__ == "__main__":
    d, qmax = int(sys.argv[1]), int(sys.argv[2])
    qs, ks, feats, n = main(d, qmax)
    y = [ks[q] for q in qs]
    def test(rows):
        return f2_consistent(rows, y)
    base = {q: [int(q % 8 == r) for r in (1, 3, 5, 7)] for q in qs}
    rows1 = [[x for v in feats[q] for x in v] + [1] for q in qs]
    rows2 = [[x for v in feats[q] for x in v] + base[q] + [1] for q in qs]
    print(d, len(qs), "symbols at 4 primes:", test(rows1), len(rows1[0]), " + q mod 8:", test(rows2), len(rows2[0]))
    json.dump({"qs": qs, "ks": [ks[q] for q in qs], "feats": [feats[q] for q in qs]}, open(f"/home/sprite/w20/work/symF_{d}.json", "w"))
