"""features of the good alpha (kappa constant) at the primes of F over q: symbols at the degree-1 primes and at the
degree-2 prime of even valuation, over the good coset"""
import sys, json
sys.path.insert(0, "/home/sprite/w13/laws")
import cypari2
import inert_256_q as Q
import inert_256_kappa as K
from inert_256_fit import eight_classes, family
from inert_257 import inert_primes


def sym(pari, F, al, pr):
    mp = pari.nfmodprinit(F, pr)
    return int(not pari.issquare(pari.nfmodpr(F, al, mp)))


def main():
    d = int(sys.argv[1]); qmax = int(sys.argv[2]); X = int(sys.argv[3])
    pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
    D = Q.fixed_field(pari, d); F = D["F"]
    qs = [q for q in inert_primes(pari, d, qmax) if Q.rank2(pari, D, d, q)]
    E, er = D["E"], pari.ellrankinit(D["E"])
    out = {}
    for q in qs:
        fam, _ = family(pari, D["E"], d, q, X)
        reps = eight_classes(pari, d, q, fam)
        if len(reps) < 8:
            print(f"d={d} q={q}: only {len(reps)} classes up to {X}", flush=True)
            continue
        base = K.classes_by_coords(pari, q, reps, fam)
        res = {m: Q.twist_rank(pari, E, er, m)[:3] for m in base.values()}
        pari.setrand(1)
        Lq, sel, G, W, f = Q.selmer_step(pari, d, q, D, reps)
        D["L"] = Lq
        i2 = [i for i in G if i not in f["xe"]][0]
        sols, kernel, prs = Q.norm_solutions(pari, D, d, q, sel[i2], even=False)
        deg1 = [pr for pr in prs if int(pr[3]) == 1]
        deg2 = [pr for pr in prs if int(pr[3]) == 2]
        n1 = q if q % 4 == 3 else 4 * q
        kappa = int(res[n1][2] == 2) if n1 in res else None
        goods = []
        for al in sols:
            A, b, ok = K.affine_fit(K.kappa_vector(pari, D, al, base, res, fam))
            assert ok
            if b == (0, 0, 0):
                goods.append(al)
        feats = []
        for al in goods:
            s1 = sorted(sym(pari, F, al, pr) for pr in deg1)
            ev = [pr for pr in deg2 if int(pari.nfeltval(F, al, pr)) % 2 == 0]
            s2 = sym(pari, F, al, ev[0]) if len(ev) == 1 else None
            feats.append((tuple(s1), s2))
        kap = K.affine_fit(K.kappa_vector(pari, D, sols[0], base, res, fam))[0]
        out[q] = dict(kappa=kap, feats=feats)
        print(f"d={d} q={q}: kappa={kap}, good alphas {len(goods)}, features (deg-1 symbols sorted, deg-2 even symbol): {sorted(set(feats))}", flush=True)
    json.dump({str(q): {"kappa": v["kappa"], "feats": [list(map(lambda t: t if not isinstance(t, tuple) else list(t), f)) for f in v["feats"]]} for q, v in out.items()}, open(f"/home/sprite/w13/work/explore5_{d}.json", "w"))

if __name__ == "__main__":
    main()
