"""Laws 67 and 68: at d = 7, the next power of 2 in W(p) by a quartic symbol, and in U(𝔫) and W(𝔫) at two primes.

At d = 7, with K = Q(√−7), ω = (1 + √−7)/2 the prime over 2 with ω ω̄ = 2, and W(p) and π_𝔭 as in (58), let
p ≡ 1 mod 4 split in K, 𝔭 = (p, ω − r) and π_𝔭 ≡ 1 mod 4, so that 4 | W(p) by (58). Then (√−7/𝔭) = 1, so the
quartic symbol (√−7/𝔭)₄ ≡ (√−7)^((p−1)/4) mod 𝔭 is ±1, and

    (67) W(p) ≡ 4 (mod 8)  ⟺  (√−7/𝔭)₄ = −(ω/𝔭)

With 𝔫, λ_i, π_𝔫, U(𝔫) and W(𝔫) as in (72), let 𝔫 = 𝔭𝔮 over two primes p and q. Then

    (68) U(𝔭𝔮) ≡ 2 (mod 4) ⟺ (λ_p/𝔮) = −1, else 4 | U(𝔭𝔮),         p ≡ 3, q ≡ 1 mod 4 (or q ≡ 3, p ≡ 1)
         W(𝔭𝔮) ≡ 4 (mod 8) ⟺ (λ_p/𝔮) = −1, where π_𝔫 ≡ −1 mod 4,   p ≡ q mod 4
         8 | W(𝔭𝔮) where π_𝔫 ≡ 1 mod 4,                              p ≡ q ≡ 3 mod 4
         W(𝔭𝔮) ≡ 4 (mod 8) ⟺ λ_p ≡ λ_q ≡ −1 (mod 4), where π_𝔫 ≡ 1 mod 4,   p ≡ q ≡ 1 mod 4

At one prime U(p) is odd and W(p) ≡ 2 mod 4 exactly where π_𝔭 ≡ −1 mod 4, by (52) and (58). (67) settles the next
power of 2 at the other half of p ≡ 1 mod 4, so L(φ, 1) ≠ 0 at three quarters of those primes. (68) does the same at
two primes, where every value is even. At d = 7, E[2] lies in E(K), and (√−7/𝔭)₄ and (ω/𝔭) are symbols of Rédei's
kind. Where p ≡ q mod 4 and π_𝔫 ≡ −1 mod 4, (λ_p/𝔮) = (λ_q/𝔭). At three primes v₂(U(𝔫)) ≥ 2, and the rank of
[(λ_i/𝔭_j)] alone does not decide equality.

The script computes W(p) by the L-value of heegner16.py, with the character of heegner5.py, at one prime over each
p below --max, and U(𝔫) and W(𝔫) as heegner16.py does, at 𝔭𝔮 and 𝔭𝔮̄ over each pq < --max2.

Controls: (ω̄/𝔭) for (ω/𝔭); the quartic symbol alone; (λ_q/𝔭) for (λ_p/𝔮), at U; π_𝔫 ≡ 1 for −1, at W.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner14.py [--max 300000] [--max2 100000]
       [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from heegner import eta2, isprime
from heegner12 import legendre
from heegner16 import job as njob
from heegner16 import lval

D = 7


def roots(p):
    """the r with r² − r + 2 ≡ 0 mod p, ascending"""
    s = next(x for x in range(p) if (x * x + D) % p == 0) if p < 200 else tonelli(-D % p, p)
    h = pow(2, -1, p)
    return sorted({(1 + s) * h % p, (1 - s) * h % p})


def tonelli(a, p):
    q, s = p - 1, 0
    while q % 2 == 0:
        q, s = q // 2, s + 1
    z = next(z for z in range(2, p) if pow(z, (p - 1) // 2, p) == p - 1)
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2, i = t2 * t2 % p, i + 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def lam(p, r):
    """λ = A + Bω generating (p, ω − r), with (λ/√−7) = 1"""
    for B in range(1, math.isqrt(4 * p // D) + 2):
        for A in range(-2 * math.isqrt(p) - B, 2 * math.isqrt(p) + 2):
            if A * A + A * B + 2 * B * B == p and (A + B * r) % p == 0:
                s = legendre(A + B * 4, D)                               # ω ≡ 4 mod √−7
                return s * A, s * B


def quartic(x, p):
    """x^((p−1)/4) mod p as ±1, for x a square mod p"""
    y = pow(x % p, (p - 1) // 4, p)
    assert y in (1, p - 1)
    return 1 if y == 1 else -1


def one(p):
    r = roots(p)[0]
    W = round((D * p) ** 0.25 * abs(lval(D, [p], [r], 1)) / (math.pi * eta2(D)))         # 𝔭 = (p, ω − r)
    return p, r, W


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300000)
    ap.add_argument("--max2", type=int, default=100000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(3, max(args.max, args.max2 // 5)) if p != D and isprime(p) and legendre(-D, p) == 1]
    work = [p for p in ps if p % 4 == 1 and p < args.max][::-1]
    pairs = []
    small = [p for p in ps if p < args.max2 // 5]
    rr = {p: roots(p)[0] for p in small}
    for i, p in enumerate(small):
        for q in small[i + 1:]:
            if p * q >= args.max2:
                break
            for s in (rr[q], 1 - rr[q]):
                pairs.append((D, (p, q), (rr[p], s)))
    pairs.sort(key=lambda j: -math.prod(j[1]))
    with multiprocessing.Pool(args.jobs) as pool:
        rows = pool.map(one, work, chunksize=16)
        prow = pool.map(njob, pairs, chunksize=16)
    c = Counter()
    for p, r, W in rows:
        A, B = lam(p, r)
        if (A % 4, B % 4) != (1, 0):                                     # π_𝔭 ≡ 1 mod 4
            c["minus", v2(W) == 1] += 1
            continue
        sd = (2 * r - 1) % p                                             # √−7 ≡ 2ω − 1
        assert legendre(sd, p) == 1
        q4, nu, nub = quartic(sd, p), legendre(r, p), legendre(1 - r, p)
        low = W != 0 and v2(W) == 2
        c["n"] += 1
        c["low"] += low
        c["zero"] += W == 0
        c["law"] += low == (q4 == -nu)
        c["ctrl nub"] += low == (q4 == -nub)
        c["ctrl alone"] += low == (q4 == -1)
    print(f"# d = 7: W(p) at p ≡ 1 mod 4 below {args.max:,}; U(𝔫) and W(𝔫) at 𝔭𝔮 and 𝔭𝔮̄ over pq < {args.max2:,}")
    print(f"(58) d = 7: π_𝔭 ≡ −1 mod 4 at {c['minus', True] + c['minus', False]} p, W ≡ 2 mod 4 at all but "
          f"{c['minus', False]}")
    print(f"(67) d = 7: π_𝔭 ≡ 1 mod 4 at {c['n']} p, W ≡ 4 mod 8 at {c['low']}, W = 0 at {c['zero']}; "
          f"(√−7/𝔭)₄ = −(ω/𝔭) exactly where W ≡ 4 mod 8 at {c['law']} of {c['n']}; controls, (ω̄/𝔭) for (ω/𝔭) "
          f"{c['ctrl nub']}, the quartic symbol alone {c['ctrl alone']}")
    t = Counter()
    for _, (p, q), (rp, rq), X in prow:
        lp, lq = lam(p, rp), lam(q, rq % q)
        a, b = legendre(lp[0] + lp[1] * rq, q), legendre(lq[0] + lq[1] * rp, p)
        if p % 4 != q % 4:
            if p % 4 == 1:
                a, b = b, a                                              # λ of the prime ≡ 3 mod 4 at the other
            t["U n"] += 1
            t["U low"] += X != 0 and v2(X) == 1
            t["U law"] += (X != 0 and v2(X) == 1) == (a == -1)
            t["U ctrl"] += (X != 0 and v2(X) == 1) == (b == -1)
            t["U 2 |"] += X % 2 == 0
        else:
            A = (lp[0] * lq[0] - 2 * lp[1] * lq[1]) % 4
            B = (lp[0] * lq[1] + lp[1] * lq[0] + lp[1] * lq[1]) % 4
            minus = (A, B) == (3, 0)
            low = X != 0 and v2(X) == 2
            t["W n", p % 4] += 1
            t["W 4 |"] += X % 4 == 0
            if minus:
                t["W minus", p % 4] += 1
                t["W law", p % 4] += low == (a == -1)
                t["W low", p % 4] += low
            else:
                t["W plus", p % 4] += 1
                t["W ctrl", p % 4] += low == (a == -1)
                t["W plus 8 |", p % 4] += X % 8 == 0
                if p % 4 == 1:
                    cp, cq = (lp[0] % 4, lp[1] % 4), (lq[0] % 4, lq[1] % 4)
                    assert cp == cq and cp in ((1, 0), (3, 0))                # λ_p ≡ λ_q ≡ ±1 mod 4
                    t["W plus low"] += low
                    t["W plus law"] += low == (cp == (3, 0))
    print(f"(68) d = 7, U: {t['U n']} 𝔫 with p ≢ q mod 4, U even at {t['U 2 |']}; U ≡ 2 mod 4 at {t['U low']}, and "
          f"exactly where (λ_p/𝔮) = −1 at {t['U law']} (λ_p of the prime ≡ 3 mod 4); control, (λ_q/𝔭): {t['U ctrl']}")
    for m in (3, 1):
        print(f"(68) d = 7, W, p ≡ q ≡ {m} mod 4: {t['W n', m]} 𝔫; π_𝔫 ≡ −1 mod 4 at {t['W minus', m]}, W ≡ 4 mod 8 "
              f"at {t['W low', m]}, and exactly where (λ_p/𝔮) = −1 at {t['W law', m]}; π_𝔫 ≡ 1 at {t['W plus', m]}, "
              f"8 | W at {t['W plus 8 |', m]}; control, the law at π_𝔫 ≡ 1: {t['W ctrl', m]} of {t['W plus', m]}")
    print(f"(68) d = 7, W, p ≡ q ≡ 1 mod 4, π_𝔫 ≡ 1 mod 4: W ≡ 4 mod 8 at {t['W plus low']} of {t['W plus', 1]}, "
          f"and exactly where λ_p ≡ λ_q ≡ −1 mod 4 at {t['W plus law']}")
    print(f"(68) d = 7: 4 | W at {t['W 4 |']} of {t['W n', 3] + t['W n', 1]}")


if __name__ == "__main__":
    main()
