"""locality test: solutions alpha, alpha' with alpha/alpha' a local square at all primes of F over v have the same
character at v: b2 depends on the 2-adic class, b3 on the q-adic, b1 on the (2, d, infinity)-adic"""
import sys
sys.path.insert(0, "/home/sprite/w13/laws")
import cypari2
import inert_256_q as Q
import inert_256_kappa as K
from inert_256_fit import eight_classes, family
from inert_257 import inert_primes


def main():
    d = int(sys.argv[1]); qsel = [int(a) for a in sys.argv[2:]]
    pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
    D = Q.fixed_field(pari, d); F = D["F"]
    qs = [q for q in inert_primes(pari, d, 200) if Q.rank2(pari, D, d, q) and (not qsel or q in qsel)]
    E, er = D["E"], pari.ellrankinit(D["E"])
    pol = F.nf_get_pol()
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
        bs = [K.affine_fit(K.kappa_vector(pari, D, al, base, res, fam))[1] for al in sols]
        P = {v: pari.idealprimedec(F, v) for v in (2, d, q)}
        def locsq(i, j, v):
            r = pari.lift(pari.Mod(sols[i] * sols[j] , pol))   # alpha*alpha' same class as alpha/alpha'
            return all(int(pari.nfislocalpower(F, pr, r, 2)) for pr in P[v])
        def realsq(i, j):
            r = pari.lift(pari.Mod(sols[i] * sols[j], pol))
            return all(int(s) > 0 for s in pari.nfeltsign(F, r))
        n = len(sols)
        cnt = {k: [0, 0] for k in ("2", "d", "q", "inf")}
        viol = {"b2|2": 0, "b3|q": 0, "b1|2,d,inf": 0, "b1|d,inf": 0, "b2|2,d,inf": 0}
        same = {"2": 0, "q": 0, "2d_inf": 0}
        for i in range(n):
            for j in range(i + 1, n):
                l2, ld, lq, li = locsq(i, j, 2), locsq(i, j, d), locsq(i, j, q), realsq(i, j)
                for k, v in zip(("2", "d", "q", "inf"), (l2, ld, lq, li)):
                    cnt[k][int(v)] += 1
                if l2:
                    same["2"] += 1
                    viol["b2|2"] += bs[i][1] != bs[j][1]
                if lq:
                    same["q"] += 1
                    viol["b3|q"] += bs[i][2] != bs[j][2]
                if l2 and ld and li:
                    same["2d_inf"] += 1
                    viol["b1|2,d,inf"] += bs[i][0] != bs[j][0]
                if ld and li:
                    viol["b1|d,inf"] += bs[i][0] != bs[j][0]
        print(f"d={d} q={q}: pairs with alpha/alpha' a local square at 2/d/q/inf: {cnt}; same-2 pairs {same['2']}, same-q {same['q']}, same-(2,d,inf) {same['2d_inf']}; violations: {viol}", flush=True)

if __name__ == "__main__":
    main()
