"""derive alpha_q from N_{F/L}(alpha) = xi_2 in G_q, compare symbols with the data S_q (g2_S_<d>.json)"""
import sys, json, itertools, random
sys.path.insert(0, '/home/sprite/w9/laws'); sys.path.insert(0, '/home/sprite/w9/work')
import numpy as np
from g2_fit import init, _st
from inert_256_fit import f2_space, norm_square_basis, combine, h1_classes, same_class, local_image
from inert_255_proof import in_span, loc_sq
from inert_cassels import f2_solve, f2_rank, f2_kernel

def symvec(pari, F, e, p):
    out = []
    for pr in [pr for pr in pari.idealprimedec(F, p) if int(pr[3]) == 3][:2]:
        mp = pari.nfmodprinit(F, pr)
        out.append(0 if pari.issquare(pari.nfmodpr(F, e, mp)) else 1)
    return out

def main(d):
    init(d)
    pari, F, Lpol, u = _st["pari"], _st["F"], _st["Lpol"], _st["u"]
    E = _st["E"]
    from inert_256_fit import setup
    _, a4, a6, _ = setup(pari, d)
    res = json.load(open(f"/home/sprite/w9/work/g2_S_{d}.json"))
    ps = sorted(set.intersection(*[set(map(int, r["S"].keys())) for r in res]))
    pari.setrand(1)
    L = pari.bnfinit(Lpol, 1)
    Lnf = pari.nfinit(Lpol)
    Rr = pari.rnfinit(L, pari("x") ** 2 - u)
    for r in res:
        q = r["q"]
        pari.setrand(1)
        Lq, gens, sel = h1_classes(pari, Lpol, (2, d, q))
        rng = random.Random(1)
        m = q if q % 4 == 3 else 4 * q
        W = {v: local_image(pari, Lq, a4, a6, -m, v, rng) for v in (2, d, q)}
        G = [i for i, s in enumerate(sel) if loc_sq(pari, Lq, s, 0) and all(in_span(pari, Lq, W[v], s, v) for v in W)]
        iE = [i for i in G if same_class(pari, Lnf, sel[i], u)]
        others = [i for i in G if i not in iE]
        assert len(G) == 3 and len(iE) == 1, (G, iE)
        xi2 = sel[others[0]]
        basis = f2_space(pari, F, sorted((2, d, q)))
        els = norm_square_basis(pari, F, basis)
        sols = []
        for c in itertools.product((0, 1), repeat=len(els)):
            if not any(c):
                continue
            al = combine(pari, F, els, c)
            nrm = pari.lift(pari.rnfeltnorm(Rr, pari.rnfeltabstorel(Rr, al)))
            if same_class(pari, Lnf, nrm, xi2):
                sols.append((c, al))
        S = np.array([r["S"][str(p)] for p in ps], dtype=int)
        # characters
        chars = {"-1": [0 if int(pari.kronecker(-1, p)) == 1 else 1 for p in ps],
                 "2": [0 if int(pari.kronecker(2, p)) == 1 else 1 for p in ps],
                 "q": [0 if int(pari.kronecker(q, p)) == 1 else 1 for p in ps]}
        C = np.array([chars["-1"], chars["2"], chars["q"]], dtype=int)
        info = []
        for c, al in sols[:6]:
            sv = np.array([symvec(pari, F, al, p) for p in ps], dtype=int)
            same = bool((sv[:, 0] == sv[:, 1]).all())
            resid = (S + sv[:, 0]) % 2
            x = f2_solve(C.T.tolist(), resid.tolist())
            info.append((same, x))
        print(d, q, "kappa", r["kappa"], "#solutions of N(alpha)=xi_2:", len(sols), "first few: symbols equal at both primes, resid in <(-1/p),(2/p),(q/p)> coeffs:", info, flush=True)
if __name__ == "__main__":
    main(int(sys.argv[1]))
