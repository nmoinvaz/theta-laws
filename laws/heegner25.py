"""Law 110: the next power of 2 in (94)–(97) and (100)–(102) at corank 1, by quartic symbols, as (86) and (87) at u = 1.

Notation as in heegner22.py. Let R be the matrix of the law at u, or M of (83) and (84) at u = 1, with rank one less
than in the law, y ≠ 0 with yR = 0, y zero at the borders, and every p_i with y_i = 1 ≡ 1 mod 4. With μ_j =
(−1)^(t_j) λ_j, t = a at u = 1, and μ_y = Π_(y_j = 0) μ_j, the arguments below are squares mod 𝔭_i and

    v₂(V_u(𝔫)) = k + f + 1  ⟺  Π_(y_i = 1) (X μ_y/𝔭_i)₄ (Z/𝔭_i) = −1

with X = u and Z = z̄₇ where k₃ is odd, and X = u√−7 and Z = z₇√−7 where it is even; at (97), where t = a', z₇ and z̄₇
swap in Z. For ū, conjugate X and Z and swap the bits. f is that of the law, and −1 and 0 for (83) and (84).

The script lists 𝔫 at one prime over each p < --max, at two, three and four primes with all choices of conjugates but
the first below --max2, --max3 and --max4, and at two, three and four primes ≡ 1 mod 4 alone below --one2, --one3 and
--one4. It keeps the 𝔫 in the setting above and computes V_u there by the approximate functional equation.

Controls: u dropped from X, and z₇ and z̄₇ swapped in Z.

usage: uv run --with numpy --with cypari2 python laws/heegner25.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--one2 300000] [--one3 1000000] [--one4 10000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import twist
from heegner22 import D, LAWS, SWAP, UNITS, conj, info
from twist import leg, rank2, redei, v2

UNITS = dict(UNITS, **{"1": (1, 0)})
S7, S7B = (-1, 2), (1, -2)
Z7, Z7B = (0, 1), (1, -1)
KEEP = (83, 84, 94, 95, 96, 97, 100, 101, 102)
ENTRIES = [(83, "1", "1", True, -1, "zero", "m", (), 0), (84, "1", "1", False, 0, "zero", "a0", (), 0)] + \
    [law for law in LAWS if law[0] in KEEP]

F = None
FAMS = None


def mul(x, y):
    a, b = x
    e, f = y
    return a * e - 2 * b * f, a * f + b * e + b * f                          # z₇² = z₇ − 2


def kernel(R):
    n = len(R)
    for y in itertools.product((0, 1), repeat=n):
        if any(y) and all(sum(y[i] * R[i][j] for i in range(n)) % 2 == 0 for j in range(n)):
            return y


def setting(ps, rs, gens):
    """(law, side, y, μ) for each law whose matrix has corank 1 with the kernel as above"""
    k = len(ps)
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    bits = [info(F, p, r, A, B) for p, r, (A, B) in zip(ps, rs, gens)]
    cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
          for i in range(k)]
    out = []
    for law, u, ub, odd, f, t, s, borders, delta in ENTRIES:
        if odd != k3:
            continue
        for side in ("u", "ū"):
            tr = (lambda x: x) if side == "u" else (lambda x: SWAP[x])
            bd = tuple((tr(x), tr(y)) for x, y in borders)
            R = redei(bits, cm, tr(t), tr(s), bd, 1)
            if rank2(R) != k + len(bd) - delta - 1:
                continue
            y = kernel(R)
            if any(y[k:]) or any(y[i] and ps[i] % 4 == 3 for i in range(k)):
                continue
            tm = tr("a0" if law in (83, 84) else t)
            mu = [tuple(g) if tm == "zero" else (g[0] * (-1) ** bits[j][tm], g[1] * (-1) ** bits[j][tm])
                  for j, g in enumerate(gens)]
            out.append((law, side, y[:k], mu))
    return out


def init(P):
    global F, FAMS
    F = twist.Field(D)
    FAMS = {}
    for law, u, ub, odd, *_ in ENTRIES:
        for uu in (u, ub):
            FAMS[uu, odd] = F.family(UNITS[uu], P, odd)


def entry(law):
    return next(e for e in ENTRIES if e[0] == law)


def job(w):
    ps, rs, gens = w
    found = setting(ps, rs, gens)
    if not found:
        return None
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    keys = sorted({(entry(law)[1] if side == "u" else entry(law)[2], k3) for law, side, y, mu in found})
    xs = twist.values(F, list(ps), list(rs), [FAMS[key] for key in keys])
    return ps, rs, found, {key: round(x) for key, x in zip(keys, xs)}, max(abs(x - round(x)) for x in xs)


def quartic(x, p):
    x %= p
    assert leg(x, p) == 1
    return -1 if pow(x, (p - 1) // 4, p) == p - 1 else 1


def predict(ps, rs, y, mu, X, Z):
    """Π_(y_i = 1) (X μ_y/𝔭_i)₄ (Z/𝔭_i), or None where an argument is not a square"""
    out = 1
    for i, (p, r) in enumerate(zip(ps, rs)):
        if not y[i]:
            continue
        x = X[0] + X[1] * r
        for j, g in enumerate(mu):
            if not y[j]:
                x = x * (g[0] + g[1] * r) % p
        if leg(x % p, p) != 1:
            return None
        out *= quartic(x, p) * leg(Z[0] + Z[1] * r, p)
    return out


def xz(law, side):
    _, u, ub, odd, f, t, *_ = entry(law)
    uu = UNITS[u if side == "u" else ub]
    s7 = S7 if side == "u" else S7B
    z, zb = (Z7, Z7B) if side == "u" else (Z7B, Z7)
    if law == 97:
        z, zb = zb, z
    if odd:
        return uu, zb, (1, 0), z
    return mul(uu, s7), mul(z, s7), s7, mul(zb, s7)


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
    top = max(args.max, args.max2 // 11, args.max3 // 253, args.max4 // 7337, args.one2 // 29, args.one3 // 1073,
              args.one4 // 33263, 3000) + 1
    P = twist.Field(D).primes(top)
    P1 = {p: v for p, v in P.items() if p % 4 == 1}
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
    print(f"# d = 7: {len(work)} 𝔫 listed, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, and of primes ≡ 1 mod 4 alone below {args.one2:,}, {args.one3:,}, "
          f"{args.one4:,}, all conjugates but the first; {len(rows)} in the setting of (110), values within "
          f"{max(r[4] for r in rows):.1e} of an integer")
    c = Counter()
    for ps, rs, found, vals, _ in rows:
        k = len(ps)
        k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
        for law, side, y, mu in found:
            _, u, ub, odd, f, *_ = entry(law)
            V = vals[u if side == "u" else ub, k3]
            X, Z, X0, Zs = xz(law, side)
            got = predict(ps, rs, y, mu, X, Z)
            assert got is not None
            key = (law, side)
            if V == 0:
                c[key, "zero"] += 1
                c[key, "zero ok"] += got == 1
                continue
            hit = v2(V) == k + f + 1
            c[key, k, "n"] += 1
            c[key, k, "ok"] += (got == -1) == hit
            c[key, "hit"] += hit
            for name, (XX, ZZ) in (("u dropped", (X0, Z)), ("Z swapped", (X, Zs))):
                g = predict(ps, rs, y, mu, XX, ZZ)
                if g is not None:
                    c[key, name] += (g == -1) == hit
                    c[key, name, "n"] += 1
    for law, u, ub, odd, f, *_ in ENTRIES:
        for side, uu in (("u", u), ("ū", ub)):
            key = (law, side)
            ks = sorted({x[1] for x in c if x[0] == key and len(x) == 3 and isinstance(x[1], int)})
            n = sum(c[key, k, "n"] for k in ks)
            line = "; ".join(f"{k}: {c[key, k, 'ok']} of {c[key, k, 'n']}" for k in ks)
            ctl = ", ".join(f"{name} {c[key, name]} of {c[key, name, 'n']}" for name in ("u dropped", "Z swapped"))
            print(f"({law}) u = {uu}, k₃ {'odd' if odd else 'even'}, v₂ = k + {f + 1}: {line}; at the next power "
                  f"{c[key, 'hit']} of {n}; zeros {c[key, 'zero']}, product +1 at {c[key, 'zero ok']}; "
                  f"controls, {ctl}")


if __name__ == "__main__":
    main()
