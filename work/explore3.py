"""kappa(q) = [s(q*) = 2] against Frobenius-type candidates"""
import itertools, sys, time, json
from collections import Counter
sys.path.insert(0, "/home/sprite/w13/laws")
import cypari2
import inert_256_q as Q
from inert_257 import inert_primes
from inert_weighted import CURVES


def in_power(pari, d, P, q, j):
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[d], q)
    k = 0
    while (q + 1) >> (k + 1) << (k + 1) == q + 1:
        k += 1
    z = pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) >> min(j, k))
    return len(z) == 1


def rank_f2(rows):
    rows = [r[:] for r in rows]
    r = 0
    n = len(rows[0]) if rows else 0
    for c in range(n):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [a ^ b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def consistent(feats, y):
    """is y = feats . l + c solvable over F2"""
    A = [f + [1] for f in feats]
    r1 = rank_f2(A)
    r2 = rank_f2([a + [yy] for a, yy in zip(A, y)])
    return r1 == r2, r1


def classes_mod2(pari, bnr, pr):
    v = pari.bnrisprincipal(bnr, pr, 0)[0]
    cyc = [int(c) for c in bnr.bnr_get_cyc()]
    return [int(x) % 2 for x, c in zip(v, cyc) if c % 2 == 0]


def main():
    qmax = int(sys.argv[1]); ds = [int(a) for a in sys.argv[2:]] or list(Q.DS)
    pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
    out = {}
    for d in ds:
        t0 = time.time()
        D = Q.fixed_field(pari, d)
        qs = [q for q in inert_primes(pari, d, qmax) if Q.rank2(pari, D, d, q)]
        ms = {q: (q if q % 4 == 3 else 4 * q) for q in qs}
        res = Q.ranks(d, sorted(ms.values()), 4)
        kap = {q: int(res[ms[q]][2] == 2) for q in qs}
        for q in qs:
            assert res[ms[q]][1] + res[ms[q]][2] == 2
        P = D["P"]
        in4 = {q: int(in_power(pari, d, P, q, 2)) for q in qs}
        print(f"d={d}: {len(qs)} rank-2 inert q <= {qmax}, kappa=1 at {sum(kap.values())}, {time.time()-t0:.0f}s", flush=True)
        tab = Counter((q % 8, in4[q], kap[q]) for q in qs)
        print("  (q mod 8, P in 4E(F_q), kappa):", dict(sorted(tab.items())), flush=True)
        for mod in (3, 5, 7, d):
            t2 = Counter((q % mod, kap[q]) for q in qs) if mod < 12 else None
        # ray class tests
        L = D["L"]; F = D["F"]; Lnf = D["Lnf"]
        y = [kap[q] for q in qs]
        for name, K_, mods in (("L", L, (d, 8, 8 * d, 16 * d, 8 * d * d)), ("F", F, (d, 8, 8 * d, 16 * d))):
            nreal = int(K_.nf_get_r1()) if hasattr(K_, "nf_get_r1") else 1
            for m0 in mods:
                bnr = pari.bnrinit(K_, [m0, [1] * nreal], 0)
                feats = []
                for q in qs:
                    prs = pari.idealprimedec(K_, q)
                    prs = sorted(prs, key=lambda p: (int(p[3]), str(p)))
                    row = []
                    for pr in prs:
                        row += classes_mod2(pari, bnr, pr)
                    feats.append(row)
                dim = len(feats[0])
                ok, rk = consistent(feats, y)
                print(f"  ray class of {name}, modulus {m0}*inf: {dim} features (classes of the primes over q), rank {rk}, "
                      f"{len(qs)} equations, kappa = linear + const solvable: {ok}", flush=True)
        out[d] = dict(qs=qs, kap=kap, in4=in4)
    json.dump({d: {"qs": v["qs"], "kap": {str(q): k for q, k in v["kap"].items()}, "in4": {str(q): k for q, k in v["in4"].items()}} for d, v in out.items()}, open(f"/home/sprite/w13/work/kappa_q_{qmax}.json", "w"))

if __name__ == "__main__":
    main()
