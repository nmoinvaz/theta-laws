"""Law 116: the next power of 2 in (111)–(115) at corank 1, by quartic symbols, as (110) at d = 7.

Notation as in heegner26.py. Let M, or M̂ where the law has a border, have rank one less than full, with its left
kernel spanned by y ∈ {0, 1}^k (and 0 at the border), and every p_i with y_i = 1 ≡ 1 mod 12. Let a_i = [A_i ≡ ±3 mod 8],
μ_j = (−1)^(ℓ_j) λ_j and μ_y = Π_(y_j = 0) μ_j. Then the arguments below are squares mod 𝔭_i, and

    v₂(Y_u(𝔫)) = g + 2  ⟺  Π_(y_i = 1) (−1)^(a_i) (X μ_y/𝔭_i)₄ (Z/𝔭_i) = −1

with X = u and Z = 2 where k₃ is odd, and X = u√−3 and Z = √−3 where it is even.

The script lists 𝔫 at one prime over each p < --max, at two, three and four primes with all choices of conjugates but
the first below --max2, --max3 and --max4, and at two, three and four primes ≡ 1 mod 12 alone below --one2, --one3 and
--one4. It keeps the 𝔫 in the setting above and computes Y_u there.

Controls: the a_i dropped; Z = 1; u dropped from X; and μ_j = λ_j.

usage: uv run --with numpy --with cypari2 python laws/heegner27.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--one2 300000] [--one3 1000000] [--one4 10000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import eisenstein
import twist
from heegner26 import LAWS, UNITS, conj, matrix, rank4
from twist import leg, v2

S3 = (-1, 2)
E = None
FAMS = None


def mul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1]   # ω² = ω − 1


def left_kernel01(M):
    """the nonzero y ∈ {0, 1}^n with yM = 0"""
    n = len(M)
    out = []
    for y in itertools.product((0, 1), repeat=n):
        if not any(y):
            continue
        if all(not _col(M, y, j) for j in range(n)):
            out.append(y)
    return out


def _col(M, y, j):
    acc = 0
    for i, yi in enumerate(y):
        if yi:
            acc ^= M[i][j]
    return acc


def bits_of(ps, rs, gens):
    k = len(ps)
    m = [int(p % 12 == 7) for p in ps]
    ell = [int(A % 4 == 3) for A, B in gens]
    l2 = [int(leg(2, p) == -1) for p in ps]
    return {"m": m, "l": ell, "zero": [0] * k, "l2": l2, "l2m": [a ^ b for a, b in zip(m, l2)],
            "ll2": [a ^ b for a, b in zip(ell, l2)], "lml2": [a ^ b ^ d for a, b, d in zip(ell, m, l2)]}


def setting(ps, rs, gens):
    """(index in LAWS, y) for each law in the setting of (116)"""
    k = len(ps)
    k3 = sum(p % 12 == 7 for p in ps) % 2 == 1
    cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
          for i in range(k)]
    bits = bits_of(ps, rs, gens)
    out = []
    for idx, (law, u, odd, g0, s, b) in enumerate(LAWS):
        if odd != k3:
            continue
        q = 0 if b is None else 1
        bd = None if b is None else (bits[b[0]], bits[b[1]], b[2])
        M = matrix(cm, bits[s], bits["m"], bd)
        if rank4(M) != k + q - 1:
            continue
        ys = left_kernel01(M)
        if len(ys) != 1:
            continue
        y = ys[0]
        if any(y[k:]) or any(y[i] and bits["m"][i] for i in range(k)):
            continue
        out.append((idx, y[:k]))
    return out


def init(P):
    global E, FAMS
    E = eisenstein.Eisen()
    FAMS = {}
    for u, x in UNITS.items():
        for sgn, fam in E.family(x, P).items():
            FAMS[u, sgn == -1] = fam


def job(w):
    ps, rs, gens = w
    found = setting(ps, rs, gens)
    if not found:
        return None
    keys = sorted({(LAWS[idx][1], LAWS[idx][2]) for idx, y in found})
    xs = eisenstein.values(E, list(ps), list(rs), [FAMS[key] for key in keys])
    ys = [x * x * 2 ** (2 / 3) for x in xs]
    return ps, rs, gens, found, {key: round(v) for key, v in zip(keys, ys)}, \
        max(abs(v - round(v)) / max(1, abs(v)) ** 0.5 for v in ys)


def quartic(x, p):
    x %= p
    if leg(x, p) != 1:
        return None
    return -1 if pow(x, (p - 1) // 4, p) == p - 1 else 1


def predict(ps, rs, gens, y, X, Z, use_a=True, norm=True):
    out = 1
    for i, (p, r) in enumerate(zip(ps, rs)):
        if not y[i]:
            continue
        x = X[0] + X[1] * r
        for j, (A, B) in enumerate(gens):
            if not y[j]:
                x = x * (A + B * r) * (-1 if norm and A % 4 == 3 else 1) % p
        q = quartic(x, p)
        if q is None:
            return None
        out *= q * leg(Z[0] + Z[1] * r, p) * (-1 if use_a and gens[i][0] % 8 in (3, 5) else 1)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--one2", type=int, default=300000)
    ap.add_argument("--one3", type=int, default=1000000)
    ap.add_argument("--one4", type=int, default=10000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 7, args.max3 // 91, args.max4 // 1729, args.one2 // 13, args.one3 // 481,
              args.one4 // 23569, 3000) + 1
    P = eisenstein.Eisen().primes(top)
    P1 = {p: v for p, v in P.items() if p % 12 == 1}
    init(P)
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    for k, t in ((2, args.one2), (3, args.one3), (4, args.one4)):
        work += list(twist.products(P1, k, t, conj))
    work = list({(w[0], w[1]): w for w in work}.values())
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = [r for r in pool.imap_unordered(job, work, chunksize=16) if r]
    print(f"# K = Q(√−3): {len(work)} 𝔫 listed, one prime below {args.max:,}, two, three and four below "
          f"{args.max2:,}, {args.max3:,}, {args.max4:,}, and of primes ≡ 1 mod 12 alone below {args.one2:,}, "
          f"{args.one3:,}, {args.one4:,}, all conjugates but the first; {len(rows)} in the setting of (116), values "
          f"within {max(r[5] for r in rows):.1e} of an integer, relative to their square root")
    c = Counter()
    for ps, rs, gens, found, vals, _ in rows:
        k = len(ps)
        for idx, y in found:
            law, u, odd, g0, s, b = LAWS[idx]
            uu = UNITS[u]
            X, Z = (uu, (2, 0)) if odd else (mul(uu, S3), S3)
            V = vals[u, odd]
            got = predict(ps, rs, gens, y, X, Z)
            assert got is not None
            key = idx
            if V == 0:
                c[key, "zero"] += 1
                c[key, "zero ok"] += got == 1
                continue
            hit = v2(V) == 2 * k + g0 + 2
            c[key, k, "n"] += 1
            c[key, k, "ok"] += (got == -1) == hit
            c[key, "hit"] += hit
            X0 = (1, 0) if odd else S3
            for name, g in (("a dropped", predict(ps, rs, gens, y, X, Z, use_a=False)),
                            ("Z = 1", predict(ps, rs, gens, y, X, (1, 0))),
                            ("u dropped", predict(ps, rs, gens, y, X0, Z)),
                            ("μ = λ", predict(ps, rs, gens, y, X, Z, norm=False))):
                if g is not None:
                    c[key, name] += (g == -1) == hit
                    c[key, name, "n"] += 1
    for idx, (law, u, odd, g0, s, b) in enumerate(LAWS):
        ks = sorted({x[1] for x in c if len(x) == 3 and x[0] == idx and x[2] == "n" and isinstance(x[1], int)})
        n = sum(c[idx, k, "n"] for k in ks)
        line = "; ".join(f"{k}: {c[idx, k, 'ok']} of {c[idx, k, 'n']}" for k in ks)
        ctl = ", ".join(f"{name} {c[idx, name]} of {c[idx, name, 'n']}"
                        for name in ("a dropped", "Z = 1", "u dropped", "μ = λ"))
        print(f"({law}) u = {u}, k₃ {'odd' if odd else 'even'}, v₂(Y) = 2k {'+' if g0 + 2 >= 0 else '−'} "
              f"{abs(g0 + 2)}: {line}; at the next power {c[idx, 'hit']} of {n}; zeros {c[idx, 'zero']}, product +1 "
              f"at {c[idx, 'zero ok']}; controls, {ctl}")


if __name__ == "__main__":
    main()
