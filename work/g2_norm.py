import sys, json, itertools, random
sys.path.insert(0, '/home/sprite/w9/laws'); sys.path.insert(0, '/home/sprite/w9/work')
import numpy as np
from g2_fit import init, _st
from g2_derive import symvec
from inert_256_fit import f2_space, norm_square_basis, combine, h1_classes, same_class, local_image, conductor
from inert_255_proof import in_span, loc_sq
from inert_cassels import f2_solve

def main(d, qsel):
    init(d)
    pari, F, Lpol, u = _st["pari"], _st["F"], _st["Lpol"], _st["u"]
    from inert_256_fit import setup
    _, a4, a6, _ = setup(pari, d)
    res = json.load(open(f"/home/sprite/w9/work/g2_S_{d}.json"))
    ps = sorted(set.intersection(*[set(map(int, r["S"].keys())) for r in res]))
    L = pari.bnfinit(Lpol, 1); Lnf = pari.nfinit(Lpol)
    Rr = pari.rnfinit(L, pari("x") ** 2 - u)
    print("F signature", F.nf_get_sign(), "F poly", F.nf_get_pol())
    for r in res:
        q = r["q"]
        if qsel and q not in qsel: continue
        pari.setrand(1)
        Lq, gens, sel = h1_classes(pari, Lpol, (2, d, q))
        rng = random.Random(1)
        m = q if q % 4 == 3 else 4 * q
        W = {v: local_image(pari, Lq, a4, a6, -m, v, rng) for v in (2, d, q)}
        G = [i for i, s in enumerate(sel) if loc_sq(pari, Lq, s, 0) and all(in_span(pari, Lq, W[v], s, v) for v in W)]
        others = [i for i in G if not same_class(pari, Lnf, sel[i], u)]
        xi2 = sel[others[0]]
        basis = f2_space(pari, F, sorted((2, d, q)))
        els = norm_square_basis(pari, F, basis)
        S = np.array([r["S"][str(p)] for p in ps], dtype=int)
        chars = np.array([[0 if int(pari.kronecker(a, p)) == 1 else 1 for p in ps] for a in (-1, 2)], dtype=int)
        rows = []
        for c in itertools.product((0, 1), repeat=len(els)):
            if not any(c): continue
            al = combine(pari, F, els, c)
            nrm = pari.lift(pari.rnfeltnorm(Rr, pari.rnfeltabstorel(Rr, al)))
            if not same_class(pari, Lnf, nrm, xi2): continue
            sv = np.array([symvec(pari, F, al, p)[0] for p in ps], dtype=int)
            x = f2_solve(chars.T.tolist(), ((S + sv) % 2).tolist())
            nm, prs, real, pol = conductor(pari, F, al)
            sg = [int(pari.nfeltsign(F, al, i)) if False else 0 for i in range(1)]
            signs = pari.nfeltsign(F, al)
            vals = tuple(int(pari.nfeltval(F, al, pr)) % 2 for pr in pari.idealprimedec(F, q))
            p2 = tuple(int(pari.nfeltval(F, al, pr)) % 2 for pr in pari.idealprimedec(F, 2)) + tuple(int(pari.nfeltval(F, al, pr)) % 2 for pr in pari.idealprimedec(F, d))
            rows.append((tuple(x) if x else None, nm, tuple(prs), str(real), str(signs), vals, p2))
        good = [t for t in rows if t[5][0] == 0 and t[5][1] == 0]
        if len(sys.argv) > 2:
            mn0 = min(t[1] for t in good)
            for t in sorted(good, key=lambda t: (t[1], str(t[0]), t[3])):
                if t[1] <= mn0 * 5:
                    print("   ", t[0], t[1], t[3], t[4], t[5], t[6] if len(t) > 6 else "")
        mn = min(t[1] for t in good)
        at = [t for t in good if t[1] == mn]
        from collections import Counter
        print("q", q, "kappa", r["kappa"], "n_sol", len(rows), "n_good(val 0,0 at deg1)", len(good), "min cond norm", mn, "factor", at[0][2],
              "resid of min-cond sols:", Counter(t[0] for t in at), "real ram:", Counter(t[3] for t in at), "sorted norms", sorted(set(t[1] for t in good))[:4], flush=True)
main(int(sys.argv[1]), [int(a) for a in sys.argv[2:] if a.isdigit()])
