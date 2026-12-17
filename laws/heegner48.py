"""Law 145: the floor and the shift between weights at the inert primes 3 and 5.

Notation as in heegner47.py: X_j(u) the value of weight 2j + 2 at 𝔫, u and k₃ at d = 7, 19, 43, 67, 163, N𝔣 the
norm of the conductor. Where p is inert, β̄ ≡ β^p mod p, so (β/β̄)^j depends only on j mod p + 1. With j = pk + r,
0 ≤ r < p, let

    m_j = max(0, v_p(j!) − r) = max(0, k + v_p(k!) − r),

so m_j = 0 for j < p. At p = 3 and 5, at every unit, parity and j,

    (145)  v_p(X_j(u)) ≥ m_j,   and where m_j = m_(j+p+1) = 0,  X_(j+p+1)(u) ≡ ±(N𝔣 N𝔫)^((p+1)/2) X_j(u)  mod p

with v_p(X_j) = m_j at some 𝔫. At p = 3 the factor is 1 and (145) is (140) at j = 0, 1; at j = 2, where m₆ = 2, 9 ∣ X₆
at every 𝔫 while 3 ∤ X₂ at most. The bound is of the kind of Larson–Smith, who show that Taylor coefficients at CM
points vanish mod p^m at high degree where p is inert, here with v_p(j!) − r in place of their (m − 1)p².

The script computes X₀, X₁ by twist.py and X_j for j ≥ 2 by fixedpoint.py at 512 bits, at one prime below --max
and at products of two below --max2, with all choices of conjugates but the first, for j ≤ 7, and for j ≤ 11 where
N𝔫 < --maxhi.

Controls: the floor plus one; the shift without (N𝔣 N𝔫)^((p+1)/2) at p = 5 and mod 9 at p = 3; and the shift where
m_(j+p+1) > 0.

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner48.py [--max 300] [--max2 800]
       [--maxhi 400] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import mpmath

import fixedpoint
import heegner23
import heegner33
import twist
from heegner47 import same, vp
from twist import legtab

FIELDS = (7, 19, 43, 67, 163)
PRIMES = {7: (3, 5), 19: (3,), 43: (3, 5), 67: (3, 5), 163: (3, 5)}       # p inert: (−d/p) = −1
F = FAMS = U = MAXHI = None


def floor(j, p):
    return max(0, vp(math.factorial(j), p) - j % p)


def init(d, P, maxhi):
    global F, FAMS, U, MAXHI
    MAXHI = maxhi
    fixedpoint.S = 512                                                     # X_11 reaches 10^45
    F = twist.Field(d)
    U = heegner33.units16() if d == 7 else dict(heegner23.UNITS)
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in U.items() for k3 in (False, True)}


def job(w):
    ps, rs, gens = w
    d = F.d
    names = sorted(U)
    k3 = sum(q % 4 == 3 for q in ps) % 2 == 1
    fams = [FAMS[u, k3] for u in names]
    js = range(12 if math.prod(ps) < MAXHI else 8)
    X, c = {}, Counter()
    for j in js:
        if j <= 1:
            xs = twist.values(F, list(ps), list(rs), fams, j=j)
        else:
            xs = [abs(x) for x, _ in fixedpoint.twist_values(F, list(ps), list(rs), fams, j, legtab, 100)]
        for u, x in zip(names, xs):
            m = int(mpmath.nint(x))
            c["err", j] = max(c["err", j], float(abs(x - m)))
            c["big", j] = max(c["big", j], float(x))
            X[j, u] = m
    for p in PRIMES[d]:
        h = (p + 1) // 2
        for u, (T, ex, e) in zip(names, fams):
            N = 2 ** ex * d ** e * math.prod(ps)
            for j in js:
                x, m = X[j, u], floor(j, p)
                key = d, p, j
                c[key, "n"] += 1
                c[key, "floor"] += vp(x, p) >= m
                c[key, "at"] += vp(x, p) == m
                c[key, "floor + 1"] += vp(x, p) >= m + 1
                j1 = j + p + 1
                if j1 not in js:
                    continue
                y, z = X[j1, u], pow(N, h, p ** 2) * x
                if m == 0 and floor(j1, p) == 0:
                    c[key, "shift n"] += 1
                    c[key, "shift"] += same(y, z, p)
                    c[key, "no N"] += same(y, x, p) if p == 5 else same(y, z, 9)
                else:
                    c[key, "off n"] += 1
                    c[key, "off"] += same(y, z, p)
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300)
    ap.add_argument("--max2", type=int, default=800)
    ap.add_argument("--maxhi", type=int, default=400)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--fields", default=",".join(map(str, FIELDS)))
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, 3000) + 1
    for d in map(int, args.fields.split(",")):
        P = {p: v for p, v in twist.Field(d).primes(top).items() if p > 5}
        conj = heegner33.conj if d == 7 else heegner23.conj
        work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
        work += list(twist.products(P, 2, args.max2, conj))
        work.sort(key=lambda w: -math.prod(w[0]))
        c = Counter()
        with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P, args.maxhi)) as pool:
            for r in pool.imap_unordered(job, work, chunksize=1):
                for key, v in r.items():
                    c[key] = max(c[key], v) if key[0] in ("err", "big") else c[key] + v
        errs = ", ".join(f"X_{j} within {c['err', j]:.1e} up to {c['big', j]:.1e}" for j in range(12) if c['big', j])
        print(f"# d = {d}: {len(work)} 𝔫; {errs}")
        for p in PRIMES[d]:
            t = Counter()
            for j in range(12):
                key = d, p, j
                if not c[key, "n"]:
                    continue
                line = (f"(145) d = {d}, p = {p}, j = {j}, m_j = {floor(j, p)}: floor {c[key, 'floor']} of "
                        f"{c[key, 'n']}, at it {c[key, 'at']}")
                if c[key, "shift n"]:
                    line += f"; X_{j + p + 1} {c[key, 'shift']} of {c[key, 'shift n']}"
                if c[key, "off n"]:
                    line += f"; off the law, X_{j + p + 1} {c[key, 'off']} of {c[key, 'off n']}"
                ctl = "without N" if p == 5 else "mod 9"
                line += f"; controls, floor + 1 {c[key, 'floor + 1']}"
                if c[key, "shift n"]:
                    line += f", {ctl} {c[key, 'no N']}"
                print(line)
                for name in ("n", "floor", "floor + 1", "shift n", "shift", "no N", "off n", "off"):
                    t[name] += c[key, name]
                t["reached"] += c[key, "at"] > 0
                t["js"] += 1
            print(f"# (145) d = {d}, p = {p}: floor {t['floor']} of {t['n']}, reached at {t['reached']} of {t['js']} "
                  f"weights; shift {t['shift']} of {t['shift n']}; controls, floor + 1 {t['floor + 1']}, "
                  f"{'without N' if p == 5 else 'mod 9'} {t['no N']}, off the law {t['off']} of {t['off n']}")


if __name__ == "__main__":
    main()
