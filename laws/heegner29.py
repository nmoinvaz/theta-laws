"""Law 118: the corank bound of (85) for the twists by S-units at d = 7 and over Q(√−3).

At d = 7, with R, q and δ as in heegner22.py for each line of (93)–(102), and over Q(√−3), with M or M̂ and q as in
heegner26.py for each line of (111)–(115),

    v₂(V_u(𝔫)) ≥ k + f + corank R,      v₂(Y_u(𝔫)) ≥ g + 2 corank M,

with corank R = k + q − δ − rank R over F₂ and corank M = k + q − rank M over F₄. So each dimension of the kernel
raises the floor of (93)–(115) by one power of 2 in V, two in Y = 2^(2/3) V², as (85) says at u = 1.

The script computes the values of heegner22.py, heegner26.py and heegner24.py at one prime and at two, three and four
primes with all choices of conjugates but the first, and tallies v₂ above the floor by corank.

Controls: the corank of the matrix with no border, and s = 0 at d = 7 or s toggled over Q(√−3); and over Q(i), the
corank of L + diag s in (108), and of L + diag s or L in (109), which does not bound v₂ so.

usage: uv run --with numpy --with cypari2 python laws/heegner29.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import eisenstein
import gaussian
import heegner22 as H7
import heegner24 as Hi
import heegner26 as H3
import twist
from twist import leg, rank2, redei, v2


def rows(mod, P, args, conj):
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=mod.init, initargs=(P,)) as pool:
        return pool.map(mod.job, work, chunksize=8)


def symbols(ps, rs, gens):
    k = len(ps)
    return [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
            for i in range(k)]


def tally(c, key, V, floor, step, cr, cr0):
    c[key, "n"] += 1
    c[key, cr, "n"] += 1
    if V == 0:
        c[key, cr, "zero"] += 1
        return
    e = v2(V) - floor
    c[key, "bad"] += e < step * cr
    c[key, "bad0"] += e < step * cr0
    c[key, cr, "at"] += e == step * cr


def line(c, key, name):
    crs = sorted({x[1] for x in c if len(x) == 3 and x[0] == key and x[2] == "n"})
    parts = "; ".join(f"corank {cr}: {c[key, cr, 'n']}, at the bound {c[key, cr, 'at']}, zeros {c[key, cr, 'zero']}"
                      for cr in crs)
    return f"{name}: {parts}; below the bound {c[key, 'bad']} of {c[key, 'n']}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    c = Counter()

    top = max(args.max, args.max2 // 11, args.max3 // 253, args.max4 // 7337, 3000) + 1
    P = twist.Field(H7.D).primes(top)
    H7.init(P)
    R7 = rows(H7, P, args, H7.conj)
    for ps, rs, gens, vals, _ in R7:
        k = len(ps)
        bits = [H7.info(H7.F, p, r, A, B) for p, r, (A, B) in zip(ps, rs, gens)]
        cm = symbols(ps, rs, gens)
        for law, u, ub, k3, f, t, s, borders, delta in H7.LAWS:
            if (u, k3) not in vals:
                continue
            for side, uu, tr in (("u", u, lambda x: x), ("ū", ub, lambda x: H7.SWAP[x])):
                bd = tuple((tr(x), tr(y)) for x, y in borders)
                cr = k + len(bd) - delta - rank2(redei(bits, cm, tr(t), tr(s), bd, 1))
                cr0 = k - rank2(redei(bits, cm, tr(t), "zero"))
                tally(c, (7, law, side, k3), vals[uu, k3], k + f, 1, cr, cr0)

    top = max(args.max, args.max2 // 7, args.max3 // 91, args.max4 // 1729, 3000) + 1
    P = eisenstein.Eisen().primes(top)
    H3.init(P)
    R3 = rows(H3, P, args, H3.conj)
    for ps, rs, gens, vals, _ in R3:
        k = len(ps)
        k3 = sum(p % 12 == 7 for p in ps) % 2 == 1
        cm = symbols(ps, rs, gens)
        m = [int(p % 12 == 7) for p in ps]
        ell = [int(A % 4 == 3) for A, B in gens]
        l2 = [int(leg(2, p) == -1) for p in ps]
        bits = {"m": m, "l": ell, "zero": [0] * k, "l2": l2, "l2m": [a ^ b for a, b in zip(m, l2)],
                "ll2": [a ^ b for a, b in zip(ell, l2)], "lml2": [a ^ b ^ d for a, b, d in zip(ell, m, l2)]}
        for law, u, odd, g0, s, b in H3.LAWS:
            if odd != k3:
                continue
            q = 0 if b is None else 1
            bd = None if b is None else (bits[b[0]], bits[b[1]], b[2])
            cr = k + q - H3.rank4(H3.matrix(cm, bits[s], m, bd))
            cr0 = k - H3.rank4(H3.matrix(cm, bits["zero" if s == "l" else "l"], m))
            tally(c, (3, law, u, odd), vals[u, odd], 2 * k + g0, 2, cr, cr0)

    top = max(args.max, args.max2 // 5, args.max3 // 65, args.max4 // 1105, 3000) + 1
    P = gaussian.Gauss().primes(top)
    Hi.init(P)
    Ri = rows(Hi, P, args, Hi.conj)
    for ps, rs, gens, vals, _ in Ri:
        k = len(ps)
        sgn = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1
        cm = symbols(ps, rs, gens)

        def lap(s):
            return [[(sum(cm[i]) + s[i]) % 2 if i == j else cm[i][j] for j in range(k)] for i in range(k)]
        for law, u, f, other in Hi.LAWS:
            if (u, sgn) not in vals:
                continue
            a, b = Hi.UNITS[u]
            if u == "1":
                cr = k - 1 - rank2(lap([0] * k))
            else:
                cr = k - rank2(lap([int(leg(a + b * r, p) == -1) for p, r in zip(ps, rs)]))
            tally(c, ("i", law, u, sgn), vals[u, sgn], k + f, 1, cr, cr)

    print(f"# d = 7: {len(R7)} 𝔫; Q(√−3): {len(R3)} 𝔫; Q(i): {len(Ri)} 𝔫; one prime below {args.max:,}, two, three and "
          f"four below {args.max2:,}, {args.max3:,}, {args.max4:,}, all conjugates but the first; values within "
          f"{max(r[4] for r in R7 + R3 + Ri):.1e} of an integer")
    for law, u, ub, k3, *_ in H7.LAWS:
        for side, uu in (("u", u), ("ū", ub)):
            key = (7, law, side, k3)
            print(f"(118) at ({law}) {line(c, key, f'u = {uu}, k₃ ' + ('odd' if k3 else 'even'))}; "
                  f"control, s = 0 and no border: {c[key, 'bad0']}")
    for law, u, odd, *_ in H3.LAWS:
        key = (3, law, u, odd)
        print(f"(118) at ({law}) {line(c, key, f'u = {u}, k₃ ' + ('odd' if odd else 'even'))}; "
              f"control, s toggled and no border: {c[key, 'bad0']}")
    for law, u, f, other in Hi.LAWS:
        for sgn in (1, -1):
            key = ("i", law, u, sgn)
            if c[key, "n"]:
                print(f"control at {law} over Q(i) {line(c, key, f'u = {u}, k₅ ' + ('odd' if sgn < 0 else 'even'))}")


if __name__ == "__main__":
    main()
