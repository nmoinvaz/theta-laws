"""dictionary test: b = (b1, b2, b3) of every solution alpha against the valuations at the primes of F over 2, d, q and
the signs at the real places"""
import itertools, sys, time
sys.path.insert(0, "/home/sprite/w13/laws")
import cypari2
import inert_256_q as Q
import inert_256_kappa as K
from inert_256_fit import eight_classes, family
from inert_257 import inert_primes


def f2_solve(A, y):
    """solve A x = y over F2; returns one solution or None"""
    n = len(A[0])
    rows = [list(r) + [yy] for r, yy in zip(A, y)]
    piv = []
    r = 0
    for c in range(n):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [a ^ b for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    if any(row[-1] and not any(row[:-1]) for row in rows):
        return None, piv
    x = [0] * n
    for i, c in enumerate(piv):
        x[c] = rows[i][-1]
    return x, piv


def main():
    d = int(sys.argv[1]); qsel = [int(a) for a in sys.argv[2:]]
    pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
    D = Q.fixed_field(pari, d)
    F = D["F"]
    qs = [q for q in inert_primes(pari, d, 200) if Q.rank2(pari, D, d, q)]
    if qsel:
        qs = [q for q in qs if q in qsel]
    E, er = D["E"], pari.ellrankinit(D["E"])
    for q in qs:
        fam, _ = family(pari, D["E"], d, q, 500000)
        reps = eight_classes(pari, d, q, fam)
        base = K.classes_by_coords(pari, q, reps, fam)
        res = {m: Q.twist_rank(pari, E, er, m)[:3] for m in base.values()}
        pari.setrand(1)
        Lq, sel, G, W, f = Q.selmer_step(pari, d, q, D, reps)
        D["L"] = Lq
        i2 = [i for i in G if i not in f["xe"]][0]
        sols, kernel, prs = Q.norm_solutions(pari, D, d, q, sel[i2], even=False)
        P2 = pari.idealprimedec(F, 2); Pd = pari.idealprimedec(F, d); Pq = prs
        names = [f"v2[e{int(p[2])}f{int(p[3])}]" for p in P2] + [f"vd[e{int(p[2])}f{int(p[3])}]" for p in Pd] + \
                [f"vq[f{int(p[3])}]" for p in Pq] + ["sign1", "sign2"]
        rows, bs = [], []
        for al in sols:
            kv = K.kappa_vector(pari, D, al, base, res, fam)
            A, b, ok = K.affine_fit(kv)
            assert ok
            feats = [int(pari.nfeltval(F, al, p)) % 2 for p in P2] + [int(pari.nfeltval(F, al, p)) % 2 for p in Pd] + \
                    [int(pari.nfeltval(F, al, p)) % 2 for p in Pq]
            sg = pari.nfeltsign(F, al)
            feats += [int(s < 0) for s in sg]
            rows.append(feats + [1])
            bs.append(b)
        out = []
        for i in range(3):
            x, piv = f2_solve(rows, [b[i] for b in bs])
            out.append((x, len(piv)))
        print(f"d={d} q={q} cols {names + ['const']} rank {out[0][1]}")
        for i in range(3):
            x = out[i][0]
            print(f"   b{i+1}:", None if x is None else {n: v for n, v in zip(names + ['const'], x) if v}, flush=True)

if __name__ == "__main__":
    main()
