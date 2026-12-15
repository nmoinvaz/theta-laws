"""Law 119: the next power of 2 in (109) at u = 1 over Q(i), by quartic symbols, as (117) at u = i.

Notation as in heegner24.py and heegner28.py, with λ_i = A_i + B_i i primary. Let u = 1, k₅ odd and rank L = k − 2, so
that the kernel of the Laplacian L holds a y other than 0 and (1, …, 1). Of y and its complement, at most one avoids
the p_i ≡ 5 mod 8; let y be that one, where it exists. With b_i = [B_i ≡ 4 mod 8] and λ_y = Π_(y_j = 0) λ_j, i λ_y is
a square mod 𝔭_i at every y_i = 1, and

    v₂(V_1(𝔫)) = k + 1  ⟺  Π_(y_i = 1) (−1)^(b_i) (i λ_y/𝔭_i)₄ = −1.

The script lists 𝔫 at two, three and four primes with all choices of conjugates but the first below --max2, --max3 and
--max4, keeps those in the setting above and computes V_1 there.

Controls: the b_i dropped; and λ_y alone, without i.

usage: uv run --with numpy --with cypari2 python laws/heegner30.py [--max2 100000] [--max3 1000000]
       [--max4 10000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import gaussian
import twist
from gaussian import leg
from heegner24 import conj
from heegner28 import quartic
from twist import rank2, v2

G = None
FAM = None


def setting(ps, rs, gens):
    k = len(ps)
    if sum(p % 8 == 5 for p in ps) % 2 == 0:
        return None
    cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
          for i in range(k)]
    L = [[sum(cm[i]) % 2 if i == j else cm[i][j] for j in range(k)] for i in range(k)]
    if rank2(L) != k - 2:
        return None
    for y in itertools.product((0, 1), repeat=k):
        if any(y) and not all(y) and all(sum(y[i] * L[i][j] for i in range(k)) % 2 == 0 for j in range(k)):
            if all(ps[i] % 8 == 1 for i in range(k) if y[i]):
                return y
    return None


def init(P):
    global G, FAM
    G = gaussian.Gauss()
    FAM = G.family((1, 0), P)[-1]


def job(w):
    ps, rs, gens = w
    y = setting(ps, rs, gens)
    if y is None:
        return None
    x = gaussian.values(G, list(ps), list(rs), [FAM])[0] * 2 ** 0.25          # t = 1 at u = 1, k₅ odd
    return ps, rs, gens, y, round(x), abs(x - round(x))


def predict(ps, rs, gens, y, X, use_b=True):
    out = 1
    for i, (p, r) in enumerate(zip(ps, rs)):
        if not y[i]:
            continue
        x = X[0] + X[1] * r
        for j, g in enumerate(gens):
            if not y[j]:
                x = x * (g[0] + g[1] * r) % p
        q = quartic(x, p)
        if q is None:
            return None
        out *= q * (-1 if use_b and gens[i][1] % 8 == 4 else 1)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max2", type=int, default=100000)
    ap.add_argument("--max3", type=int, default=1000000)
    ap.add_argument("--max4", type=int, default=10000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max2 // 5, args.max3 // 65, args.max4 // 1105, 3000) + 1
    P = gaussian.Gauss().primes(top)
    init(P)
    work = []
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = [r for r in pool.imap_unordered(job, work, chunksize=16) if r]
    print(f"# K = Q(i), u = 1: {len(work)} 𝔫 listed, two, three and four primes below {args.max2:,}, {args.max3:,}, "
          f"{args.max4:,}, all conjugates but the first; {len(rows)} in the setting of (119), values within "
          f"{max(r[5] for r in rows):.1e} of an integer")
    c = Counter()
    for ps, rs, gens, y, V, _ in rows:
        k = len(ps)
        got = predict(ps, rs, gens, y, (0, 1))
        assert got is not None
        if V == 0:
            c["zero"] += 1
            c["zero ok"] += got == 1
            continue
        hit = v2(V) == k + 1
        assert v2(V) >= k + 1
        c[k, "n"] += 1
        c[k, "ok"] += (got == -1) == hit
        c["hit"] += hit
        for name, g in (("b dropped", predict(ps, rs, gens, y, (0, 1), use_b=False)),
                        ("i dropped", predict(ps, rs, gens, y, (1, 0)))):
            if g is not None:
                c[name] += (g == -1) == hit
                c[name, "n"] += 1
    ks = sorted({key[0] for key in c if isinstance(key, tuple) and isinstance(key[0], int)})
    n = sum(c[k, "n"] for k in ks)
    line = "; ".join(f"{k}: {c[k, 'ok']} of {c[k, 'n']}" for k in ks)
    ctl = ", ".join(f"{name} {c[name]} of {c[name, 'n']}" for name in ("b dropped", "i dropped"))
    print(f"(119) u = 1, k₅ odd, v₂(V) = k + 1: {line}; at the next power {c['hit']} of {n}; zeros {c['zero']}, "
          f"product +1 at {c['zero ok']}; controls, {ctl}")


if __name__ == "__main__":
    main()
