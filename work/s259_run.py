"""collect s of ellrank over the (q1,q2)-family: usage s259_run.py d NMAX npairs  -> work/s259/d<d>.json
pairs: the first npairs of rank 2 and the first npairs of rank 4, ordered by q1*q2 (q <= 600)"""
import sys, json, itertools, time
sys.path.insert(0, '/home/sprite/w11/laws')
from multiprocessing import get_context
import numpy as np
import cypari2
import inert_258 as I
from inert_256_fit import cell_prime_table, setup
from inert_257 import inert_primes


def fam(pari, E, d, q1, q2, X):
    top = X
    ps, cell = cell_prime_table(pari, E, d, top)
    ok = np.ones(top + 1, dtype=bool)
    ok[0] = False
    ok[::2] = False
    ok[d::d] = False
    for p in ps:
        if p in cell:
            ok[p * p::p * p] = False
        else:
            ok[p::p] = False
    out = {}
    for n in np.flatnonzero(ok):
        n = int(n)
        out[I.fund(q1 * q2 * n)] = n
    return out


def main(d, X, npairs):
    t0 = time.time()
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    E, a4, a6, Lpol = setup(pari, d)
    I.init(d, 10**9)
    a = I._st["a"]
    qs = inert_primes(pari, d, 600)
    infos = {q: I.q_info((q, True, qs)) for q in qs if True}
    pairs = []
    for x, y in itertools.combinations(qs, 2):
        if a == 2 and (any(infos[x]["vec"]) or any(infos[y]["vec"])) and not (infos[x]["heavy"] and infos[y]["heavy"]):
            pass
        pr = I.predict(a, infos, x, y) if ("sym" in infos[x] or any(infos[x]["vec"])) and ("sym" in infos[y] or any(infos[y]["vec"])) else None
        if pr is not None and pr[0] in (2, 4):
            pairs.append((x * y, x, y, pr[0], pr[1], pr[2]))
    pairs.sort()
    sel = [p for p in pairs if p[3] == 2][:npairs] + [p for p in pairs if p[3] == 4][:npairs]
    print(d, "pairs:", [(p[1], p[2], p[3]) for p in sel], flush=True)
    res = {}
    with get_context("spawn").Pool(3, initializer=I.init, initargs=(d, 7 * 10**8)) as pool:
        for _, x, y, rk, v, c in sel:
            f = fam(pari, E, d, x, y, X)
            r, fb = I.ranks(pool, f.keys())
            res[f"{x},{y}"] = dict(rank=rk, v=v, c=c, fb=fb, data={m: [f[m], r[m][0], r[m][1], r[m][2]] for m in f})
            print(d, x, y, "rank", rk, "twists", len(f), "fallbacks", fb, f"{time.time()-t0:.0f}s", flush=True)
    json.dump(res, open(f"/home/sprite/w11/work/s259/d{d}.json", "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
