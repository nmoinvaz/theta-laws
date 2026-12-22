import sys, json, itertools
sys.path.insert(0, '/home/sprite/w9/laws'); sys.path.insert(0, '/home/sprite/w9/work')
import numpy as np
from g2_fit import init, _st
from inert_256_fit import f2_space
from inert_cassels import f2_solve, f2_rank

def symvec(pari, F, e, p):
    out = []
    for pr in [pr for pr in pari.idealprimedec(F, p) if int(pr[3]) == 3][:2]:
        mp = pari.nfmodprinit(F, pr)
        out.append(0 if pari.issquare(pari.nfmodpr(F, e, mp)) else 1)
    return out

def main(d):
    init(d)
    pari, F = _st["pari"], _st["F"]
    res = json.load(open(f"/home/sprite/w9/work/g2_S_{d}.json"))
    ps = sorted(set.intersection(*[set(map(int, r["S"].keys())) for r in res]))
    basis0 = f2_space(pari, F, [2, d])
    U = np.array([[symvec(pari, F, b, p)[0] for p in ps] for b in basis0] + [[1] * len(ps)], dtype=int)
    print(d, "fixed basis size", len(basis0), "rank of U(all)+const:", f2_rank(U.tolist()), "primes", len(ps))
    for r in res:
        q = r["q"]
        S = np.array([r["S"][str(p)] for p in ps], dtype=int)
        out = []
        prs = [pr for pr in pari.idealprimedec(F, q) if int(pr[3]) == 2]
        for pr in prs:
            g = pari.bnfisprincipal(F, pr, 1)[1]
            g = pari.nfbasistoalg(F, g)
            B = np.array([symvec(pari, F, g, p)[0] for p in ps], dtype=int)
            R = (S + B) % 2
            A = U.T.tolist()
            x = f2_solve(A, R.tolist())
            out.append(x)
        print(" q", q, "kappa", r["kappa"], "R in U(all)+const for pi over Q, Q':", [o is not None for o in out], "coeffs:", out, flush=True)
main(int(sys.argv[1]))
