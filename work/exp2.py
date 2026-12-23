import argparse
import itertools
import sys
import time
from collections import Counter
from multiprocessing import get_context

sys.path.insert(0, "/home/sprite/w25/laws")
import inert_259_kappa as K  # noqa: E402
import inert_262 as Q  # noqa: E402
import inert_local2 as LL  # noqa: E402
from inert_256_fit import same_class  # noqa: E402
from inert_257 import kummer_class  # noqa: E402


def run(a):
    t0 = time.time()
    for d in a.d:
        en = Q.engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        xiE, PE = kummer_class(pari, d, en.Lpol)
        qs = [q for q in en.pool if q <= a.Q]
        out = []
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            for q in qs:
                T = (q,)
                if len(en.sel(T, 1)) < 2:
                    continue
                g = LL.group_info(en, T)
                if g["r"] != 2:
                    continue
                G = g["G"]
                xs = [en.element(m, T) for m in G]
                tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
                engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(2)}
                e = [cm for cm in tab if same_class(pari, en.Lnf, tab[cm][0], xiE)]
                assert len(e) == 1
                e = e[0]
                m_ = Q.fund(q)
                got, fb = Q.ranks(pool, {m_})
                kappa = int(got[m_][2] == 2)
                fcache = {}
                fld = LL.det_field(en, T, tab, e, fcache)
                F = fld["F"]
                xo = [cm for cm in tab if cm != e]
                row = None
                for x in xo:
                    sol = Q.norm_solutions(en, T, fld, engm[x])
                    if sol is None:
                        continue
                    part, kern = sol
                    prs = pari.idealprimedec(F, q)
                    d1 = [p for p in prs if int(p[3]) == 1]
                    d2 = [p for p in prs if int(p[3]) == 2]
                    p2 = pari.idealprimedec(F, 2)
                    rows = []
                    for c in range(1 << len(kern)):
                        bits = part
                        for i, kv in enumerate(kern):
                            if c >> i & 1:
                                bits ^= kv
                        al = Q.alpha_of(pari, fld, bits)
                        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
                        assert ok
                        Dq = -q
                        l2 = [int(pari.nfhilbert(F, Dq, al, p) == -1) for p in p2] if tab[e][1][0] else None
                        sg = pari.nfeltsign(F, al)
                        linf = [int(int(s) < 0) for s in sg]
                        l1 = [int(pari.nfhilbert(F, Dq, al, p) == -1) for p in d1]
                        l2q = [int(pari.nfhilbert(F, Dq, al, p) == -1) for p in d2]
                        rows.append((l2, linf, l1, l2q, [int(pari.nfeltval(F, al, p)) % 2 for p in d1]))
                    row = (x, rows, len(kern))
                    break
                out.append((q, kappa, tab[e][1], row))
                if row is None:
                    print(d, q, "no alpha with xi=xi_E", flush=True)
                    continue
                x, rows, nk = row
                # test constancy of sums
                res = {}
                for i1 in range(2):
                    for i2 in range(2):
                        for ii in range(len(rows[0][1])):
                            for i2p in range(len(rows[0][0])) if rows[0][0] else [None]:
                                vals = set()
                                for l2, linf, l1, l2q, par in rows:
                                    s = l1[i1] ^ l2q[i2] ^ linf[ii] ^ (l2[i2p] if l2 else 0)
                                    vals.add(s)
                                res[(i1, i2, ii, i2p)] = vals
                print(d, q, "kappa", kappa, "triv2", tab[e][1][0], "nalpha", len(rows),
                      "const-sums:", {k: v for k, v in res.items() if len(v) == 1},
                      f"{time.time() - t0:.0f}s", flush=True)
            Q.ranks  # noqa


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=[19])
    ap.add_argument("--Q", type=int, default=200)
    ap.add_argument("--Qpool", type=int, default=400)
    ap.add_argument("--workers", type=int, default=3)
    run(ap.parse_args())
