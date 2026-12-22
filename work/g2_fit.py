"""goal 2: S_q(p) for the rank-2 inert q <= QMAX at each d, with xi_1 = xi_E fixed (F = L(sqrt xi_E) independent of q).
usage: g2_fit.py d [d ...]   -> work/g2_S_<d>.json"""
import sys
import json
import random
import time
from multiprocessing import get_context

sys.path.insert(0, '/home/sprite/w9/laws')
import cypari2
from inert_256_fit import setup, cell_prime_table, f2_space, norm_square_basis, combine
from inert_cassels import f2_solve, f2_kernel, f2_rank, symbols
from inert_weighted import CURVES

QMAX = 200
NDATA = 110
PBIG = 4000
_st = {}


def kummer(pari, d, Lpol):
    E = pari.ellinit(CURVES[d])
    P = pari.ellrank(E)[3][0]
    X = 36 * P[0] + 3 * E[5]
    return pari.lift(pari.Mod(pari.denominator(X) * (X - pari("t")), Lpol)), P


def init(d):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    u, P = kummer(pari, d, Lpol)
    L = pari.bnfinit(Lpol, 1)
    rnf = pari.rnfequation(L, pari("x") ** 2 - u, 1)
    pari.setrand(1)
    F = pari.bnfinit(rnf[0], 1)
    _, cellbig = cell_prime_table(pari, E, d, PBIG)
    _st.update(pari=pari, d=d, E=E, F=F, er=pari.ellrankinit(E), cell=sorted(cellbig), Lpol=Lpol, u=u, P=P)


def rule_rank2(q):
    pari, P, d = _st["pari"], _st["P"], _st["d"]
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[d], q)
    z = pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) // 2)
    return len(z) == 1


def job(q):
    pari, d, E, F, er, cell = (_st[k] for k in ("pari", "d", "E", "F", "er", "cell"))
    t0 = time.time()
    pari.setrand(1)
    basis = f2_space(pari, F, sorted((2, d, q)))
    els = norm_square_basis(pari, F, basis)
    cp = [p for p in cell if p != q]
    rows, ys, used = [], [], []
    for p in cp[:NDATA]:
        sy = symbols(pari, F, els, p)
        m = q * p if q * p % 4 == 3 else 4 * q * p
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
        assert int(r[1]) + int(r[2]) == 2, (d, q, p, r)
        for v in sy:
            rows.append([1] + v)
            ys.append(int(int(r[2]) == 2))
        used.append(p)
    x = f2_solve(rows, ys)
    ok = x is not None
    rank = f2_rank(rows)
    out = dict(q=q, ok=ok, rank=rank, nels=len(els), nbasis=len(basis), used=len(used), secs=time.time() - t0)
    if ok:
        ker = f2_kernel([list(c) for c in zip(*rows)])
        out["kappa"] = x[0]
        out["ker"] = len(ker)
        S = {}
        for p in cp:
            sy = symbols(pari, F, els, p)
            if sy is None:
                continue
            S[p] = [sum(a * b for a, b in zip(x[1:], v)) % 2 for v in sy]
        out["S"] = {p: v[0] for p, v in S.items()}
        out["agree"] = all(v[0] == v[1] for v in S.values())
        out["x"] = x
        # valuation patterns of the solution coset at the primes of F over q
        out["cyc"] = [int(c) for c in F.bnf_get_cyc()]
    return out


def main():
    ds = [int(a) for a in sys.argv[1:]]
    for d in ds:
        pari = cypari2.Pari()
        E = pari.ellinit(CURVES[d])
        init(d)
        qs = [int(q) for q in pari(f"primes([3,{QMAX}])") if int(q) != d and int(pari.kronecker(-d, int(q))) == -1]
        qs = [q for q in qs if rule_rank2(q)]
        print(d, "rank-2 q:", qs, flush=True)
        with get_context("spawn").Pool(3, initializer=init, initargs=(d,)) as pool:
            res = []
            for r in pool.imap(job, qs):
                print(d, {k: v for k, v in r.items() if k not in ("S", "x")}, flush=True)
                res.append(r)
        json.dump(res, open(f"/home/sprite/w9/work/g2_S_{d}.json", "w"))


if __name__ == "__main__":
    main()
