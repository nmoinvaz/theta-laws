"""Features at inert q from F_q arithmetic: L-level Legendre bits of L(S0,2) at the degree-1 prime, plus q-class bits."""
import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_weighted import CURVES
from ray import f2_consistent
from lin import loadk

pari = cypari2.Pari(); pari.allocatemem(10**9)

def Lsetup(d):
    E = pari.ellinit(CURVES[d]); a4, a6 = -27 * int(E[9]), -54 * int(E[10])
    pol = pari(f"t^3 + ({a4})*t + ({a6})")
    L = pari.bnfinit(pol, 1)
    S = [pr for p in (2, d) for pr in pari.idealprimedec(L, p)]
    su = pari.bnfsunit(L, S)
    gens = [pari.lift(pari.nfbasistoalg(L, g)) for g in su[0]]
    gens += [pari.lift(pari.nfbasistoalg(L, u)) for u in L.bnf_get_fu()]
    gens.append(pari(-1))
    return pol, gens

def root_mod(pol, q):
    fac = pari.factormod(pol, q)
    for i in range(len(fac[0])):
        f = fac[0][i]
        if int(pari.poldegree(f)) == 1:
            return int(pari.lift(-pari.polcoef(f, 0) / pari.polcoef(f, 1)))
    raise ValueError

def leg(a, q):
    return int(pow(int(a) % q, (q - 1) // 2, q) != 1) if int(a) % q else None

def Lbits(pol, gens, q):
    r = root_mod(pol, q)
    out = []
    for g in gens:
        v = int(pari.lift(pari.subst(g, "t", pari.Mod(r, q))))
        out.append(leg(v, q))
    return out

if __name__ == "__main__":
    d, qmax = int(sys.argv[1]), int(sys.argv[2])
    ks = loadk(d, qmax); qs = sorted(ks)
    pol, gens = Lsetup(d)
    print(d, len(gens), "gens of L(S0,2)")
    B = {q: Lbits(pol, gens, q) for q in qs}
    y = [ks[q] for q in qs]
    q8 = {q: [(q % 8) in (3, 7), (q % 8) in (5, 7)] for q in qs}
    def cols(q):
        return [*B[q], *map(int, q8[q])]
    n = len(cols(qs[0]))
    # degree <= 2 monomials
    def mono(q, deg):
        v = cols(q)
        feats = [1] + v
        if deg >= 2:
            feats += [v[i] & v[j] for i, j in itertools.combinations(range(n), 2)]
        if deg >= 3:
            feats += [v[i] & v[j] & v[k] for i, j, k in itertools.combinations(range(n), 3)]
        return feats
    for deg in (1, 2, 3):
        rows = [mono(q, deg)[1:] + [1] for q in qs]
        print(d, len(qs), "deg", deg, "nfeat", len(rows[0]), f2_consistent(rows, y), flush=True)
