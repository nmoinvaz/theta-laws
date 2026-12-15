"""Law 117: the next power of 2 in (109) at u = i over Q(i), by quartic symbols, as (110) at d = 7 and (116) over
Q(√−3).

Notation as in heegner24.py, with λ_i = A_i + B_i i primary. Let u = i, k₅ odd, and L + diag s of corank 1, with
yR = 0 for y ≠ 0, and every p_i with y_i = 1 ≡ 1 mod 8. Let a_j = [A_j ≡ 3 mod 4], b_i = [B_i ≡ 4 mod 8], μ_j =
i^(a_j) λ_j and μ_y = Π_(y_j = 0) μ_j. Then i μ_y is a square mod 𝔭_i, and

    v₂(V_i(𝔫)) = k + 1  ⟺  Π_(y_i = 1) (−1)^(b_i) (i μ_y/𝔭_i)₄ = −1.

Where the kernel meets a p_i ≡ 5 mod 8, i μ_y need not be a square there.

The script lists 𝔫 at two, three and four primes with all choices of conjugates but the first below --max2, --max3 and
--max4, keeps those in the setting above and computes V_i there.

Controls: the b_i dropped; μ_j = λ_j; and the quartic symbol of μ_y alone, without i.

usage: uv run --with numpy --with cypari2 python laws/heegner28.py [--max2 300000] [--max3 3000000] [--max4 30000000]
       [--jobs 4]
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
from twist import rank2, v2

G = None
FAM = None


def gmul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def left_kernel(R):
    n = len(R)
    for y in itertools.product((0, 1), repeat=n):
        if any(y) and all(sum(y[i] * R[i][j] for i in range(n)) % 2 == 0 for j in range(n)):
            return y


def setting(ps, rs, gens):
    k = len(ps)
    if sum(p % 8 == 5 for p in ps) % 2 == 0:
        return None
    cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
          for i in range(k)]
    s = [int(leg(r, p) == -1) for p, r in zip(ps, rs)]                       # (i/𝔭) with i ≡ r mod 𝔭
    R = [[(sum(cm[i]) + s[i]) % 2 if i == j else cm[i][j] for j in range(k)] for i in range(k)]
    if rank2(R) != k - 1:
        return None
    y = left_kernel(R)
    if any(y[i] and ps[i] % 8 != 1 for i in range(k)):
        return None
    return y


def init(P):
    global G, FAM
    G = gaussian.Gauss()
    FAM = G.family((0, 1), P)[-1]


def job(w):
    ps, rs, gens = w
    y = setting(ps, rs, gens)
    if y is None:
        return None
    x = gaussian.values(G, list(ps), list(rs), [FAM])[0]
    return ps, rs, gens, y, round(x), abs(x - round(x))


def quartic(x, p):
    x %= p
    if leg(x, p) != 1:
        return None
    return -1 if pow(x, (p - 1) // 4, p) == p - 1 else 1


def predict(ps, rs, gens, y, X, use_b=True, norm=True):
    out = 1
    for i, (p, r) in enumerate(zip(ps, rs)):
        if not y[i]:
            continue
        x = X[0] + X[1] * r
        for j, g in enumerate(gens):
            if not y[j]:
                mj = gmul(g, (0, 1)) if norm and g[0] % 4 == 3 else g
                x = x * (mj[0] + mj[1] * r) % p
        q = quartic(x, p)
        if q is None:
            return None
        out *= q * (-1 if use_b and gens[i][1] % 8 == 4 else 1)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max2", type=int, default=300000)
    ap.add_argument("--max3", type=int, default=3000000)
    ap.add_argument("--max4", type=int, default=30000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max2 // 5, args.max3 // 65, args.max4 // 1105, 3000) + 1
    P = gaussian.Gauss().primes(top)
    for p, (r, A, B) in P.items():
        assert (A + B * r) % p == 0 and (r * r + 1) % p == 0
    init(P)
    work = []
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = [r for r in pool.imap_unordered(job, work, chunksize=16) if r]
    print(f"# K = Q(i), u = i: {len(work)} 𝔫 listed, two, three and four primes below {args.max2:,}, {args.max3:,}, "
          f"{args.max4:,}, all conjugates but the first; {len(rows)} in the setting of (117), values within "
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
        c[k, "n"] += 1
        c[k, "ok"] += (got == -1) == hit
        c["hit"] += hit
        for name, g in (("b dropped", predict(ps, rs, gens, y, (0, 1), use_b=False)),
                        ("μ = λ", predict(ps, rs, gens, y, (0, 1), norm=False)),
                        ("i dropped", predict(ps, rs, gens, y, (1, 0)))):
            if g is not None:
                c[name] += (g == -1) == hit
                c[name, "n"] += 1
    ks = sorted({key[0] for key in c if isinstance(key, tuple) and isinstance(key[0], int)})
    n = sum(c[k, "n"] for k in ks)
    line = "; ".join(f"{k}: {c[k, 'ok']} of {c[k, 'n']}" for k in ks)
    ctl = ", ".join(f"{name} {c[name]} of {c[name, 'n']}" for name in ("b dropped", "μ = λ", "i dropped"))
    print(f"(117) u = i, k₅ odd, v₂(V) = k + 1: {line}; at the next power {c['hit']} of {n}; zeros {c['zero']}, "
          f"product +1 at {c['zero ok']}; controls, {ctl}")


if __name__ == "__main__":
    main()
