import itertools, json, math, multiprocessing as mp, os, sys
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import numpy as np
import duodecic as D
import fermatcomposite as FC
import sexticcomposite as SC
from common import isprime
from hexagon import W, primary

def job(ps):
    n, b, w1 = FC.point(ps)
    b = next(x for x in range(b, b + 36 * n * n, 6 * n * n) if x % 36 == 9)
    th, va = SC.thetas(n, b)
    pib = []
    for p in ps:
        x, y = primary(p); pib.append(-(x + y * W.conjugate()))
    js = [D.table(p, n, w1) for p in ps]
    unit = np.all([j >= 0 for j in js], axis=0)
    choices = [range(1, 12) if p % 12 == 1 else (2, 4, 6, 8, 10) for p in ps]
    cache = {}
    def U(ex):
        if ex not in cache:
            jj = sum(e * np.where(j >= 0, j, 0) for e, j in zip(ex, js)) % 12
            ch = np.where(unit, D.Z12[jj], 0)
            odd = ch[n - 1].real < 0
            cache[ex] = (np.sum(ch * (va if odd else th)), 4 if odd else 9)
        return cache[ex]
    out = []
    for ex in itertools.product(*choices):
        if not any(e % 2 for e in ex): continue
        ex7 = tuple(7 * e % 12 for e in ex)
        if ex7 < ex: continue
        (u, cc), (u7, _) = U(ex), U(ex7)
        if abs(u) < 1e-9 or abs(u7) < 1e-9: continue
        f = [(e + 7 * e % 12) // 4 for e in ex]
        R = (u * u7) ** 3 / math.prod(q ** k for q, k in zip(pib, f))
        B = np.cbrt(R.real) / cc
        if abs(R.imag) > 1e-7 * abs(R) or abs(B - round(B)) > 1e-6 * max(1, abs(B)) or round(B) == 0: continue
        out.append(dict(ps=list(ps), ex=list(ex), B=int(round(B)), w1=w1, b=b))
    return out

if __name__ == "__main__":
    lo, hi, outf = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    PR = [p for p in range(7, 5000, 6) if isprime(p)]
    jobs = [list(q) for q in itertools.combinations(PR, int(sys.argv[5]) if len(sys.argv) > 5 else 2) if lo <= math.prod(q) < hi and any(p % 12 == 1 for p in q)]
    res = []
    with mp.get_context("spawn").Pool(int(sys.argv[4]) if len(sys.argv) > 4 else 2) as pool:
        for r in pool.imap_unordered(job, jobs, chunksize=4): res += r
    json.dump(res, open(outf, "w")); print(len(jobs), len(res))
