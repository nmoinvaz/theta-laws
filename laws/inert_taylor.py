"""Laws 171 and 173: the inert primes of the CM square roots over Q(√−3), Q(i), Q(√−7) and Q(√−2), and the
first-order congruence of Romik's sequence mod the Hasse polynomial.

Let S(k) be the square root of L(ψ^(2k−1), k) given by a nonholomorphic derivative of a theta series of weight 1/2
or 3/2 at a CM point, and j = k − 1. The five sequences checked are

    D = −3   Rodriguez Villegas and Zagier's b_n(0), j = 2n + 1, and c_n(0), j = 2n + 1 (their branches k ≡ 2, 4 mod 6)
    D = −4   Romik's d(n), the Taylor coefficients of θ₃ at i, j = 4n
    D = −7   Rodriguez Villegas and Zagier's B(k) = b_n(0), k = 2n + 1, j = 2n
    D = −8   m(j) of (168), j ≥ 0

For p inert in Q(√D) let t = ⌊j/(p + 1)⌋ and R(j) = S(j + 1) (pt)!/j!. Then

    (171) v_p(S(j + 1)) ≥ v_p(j!/(pt)!), so R(j) is p-integral, and R(j + p + 1) ≡ C_p R(j) mod p for every j ≥ 0,
          with one constant C_p ≢ 0 for each p; so v_p(S(j + 1)) = v_p(j!/(pt)!) exactly when R(j mod (p + 1)) ≢ 0

Romik's d(n) come from Krattenthaler and Müller's recursion, rescaled to integers: P_(n+1) = 12(1 − u²) P_n'
+ 2(4n + 1) u P_n − 2n(2n − 1)(u² + 3) P_(n−1), P_0 = 1, d(n) = P_(2n)(0)/18^n. P_n = 48^n f_[n]/θ₃^(4n+1) at f = θ₃,
with Zagier's modified derivatives f_[n] and u = (θ₂⁴ − θ₄⁴)/θ₃⁴, so u(i) = 0. With h = (p − 1)/2 and the Hasse
polynomial H_p(λ) = Σ_i C(h, i)² λ^i of y² = x(x − 1)(x − λ), λ = (1 + u)/2,

    (173) P_(n+h+1) ≡ (2n + 1) P_(h+1) P_n mod (p, H_p((1 + u)/2)) at every prime p ≥ 5 and n ≥ 0; at p ≡ 3 mod 4,
          u = 0 is a root, so d(n) ≡ 0 mod p for n ≥ ⌈p²/4⌉, Krattenthaler and Müller's Conjecture 45 at e = 1,
          and d((p² − 1)/4) ≡ −1 mod p where p ∤ P_(h+1)(0)

Controls: the next period after p + 1 that the indices allow, and S for R in the congruence; in (173), 2n + 2 for
2n + 1, and P_(n+h) for P_(n+h+1).

usage: uv run --with numpy --with cypari2 --with mpmath python laws/inert_taylor.py [--top 600] [--max-p 200]
"""

import argparse
import math
from fractions import Fraction

from eta27 import branches
from rvz7 import b_rec
from sqrt2_recursion import mseq


def romik_polys(N):
    """P_0, …, P_N as coefficient lists in u"""
    prev, cur, out = [0], [1], [[1]]
    for n in range(N):
        nxt = [0] * (len(cur) + 2)
        for i, c in enumerate(cur):
            if i:
                nxt[i - 1] += 12 * i * c
                nxt[i + 1] -= 12 * i * c
            nxt[i + 1] += 2 * (4 * n + 1) * c
        k = 2 * n * (2 * n - 1)
        for i, c in enumerate(prev):
            nxt[i + 2] -= k * c
            nxt[i] -= 3 * k * c
        prev, cur = cur, nxt
        out.append(cur)
    return out


def reduces(a, m, p):
    """whether m divides a in F_p[u]"""
    a, m = [c % p for c in a], [c % p for c in m]
    while m and m[-1] == 0:
        m.pop()
    inv = pow(m[-1], p - 2, p)
    while True:
        while a and a[-1] == 0:
            a.pop()
        if len(a) < len(m):
            return not a
        c, s = a[-1] * inv % p, len(a) - len(m)
        for i, mc in enumerate(m):
            a[s + i] = (a[s + i] - c * mc) % p


def hasse_u(p):
    """H_p((1 + u)/2) mod p, coefficients in u"""
    h = (p - 1) // 2
    half = pow(2, p - 2, p)
    out = [0] * (h + 1)
    for i in range(h + 1):
        t = [1]
        for _ in range(i):
            t = [((t[k] if k < len(t) else 0) + (t[k - 1] if k else 0)) * half % p for k in range(len(t) + 1)]
        for k, c in enumerate(t):
            out[k] = (out[k] + math.comb(h, i) ** 2 * c) % p
    return out


def law173(primes, top, poly_p=102):
    """(173) in F_p[u] at every p ≥ 5 below poly_p, n ≤ 3p, and at u = 0 for p ≡ 3 mod 4, n + h + 1 ≤ top"""
    out = dict(poly=0, poly_tot=0, c_n=0, c_h=0, pt=0, pt_tot=0, pt_ctl=0, nz=0, inert=0)
    big = romik_polys(top)
    p0 = [q[0] for q in big]
    for p in [p for p in primes if p >= 5]:
        h = (p - 1) // 2
        hu, c = hasse_u(p), [x % p for x in big[h + 1]]
        for n in range(3 * p + 1 if p < poly_p else 0):
            base = [0] * (len(c) + len(big[n]))
            for i, x in enumerate(c):
                for j, y in enumerate(big[n]):
                    base[i + j] = (base[i + j] + x * y) % p

            def diff(f, x):
                return [(x[i] if i < len(x) else 0) - f * (base[i] if i < len(base) else 0)
                        for i in range(max(len(x), len(base)))]
            out["poly_tot"] += 1
            out["poly"] += reduces(diff(2 * n + 1, big[n + h + 1]), hu, p)
            out["c_n"] += reduces(diff(2 * n + 2, big[n + h + 1]), hu, p)
            out["c_h"] += reduces(diff(2 * n + 1, big[n + h]), hu, p)
        if p % 4 == 3:
            out["inert"] += 1
            out["nz"] += p0[h + 1] % p != 0
            for n in range(1, top - h):
                if p0[n] % p:
                    out["pt_tot"] += 1
                    out["pt"] += (p0[n + h + 1] - (2 * n + 1) * p0[h + 1] * p0[n]) % p == 0
                    out["pt_ctl"] += (p0[n + h + 1] - (2 * n + 2) * p0[h + 1] * p0[n]) % p == 0
    return out


def romik(N):
    """d(0), …, d(N)"""
    prev, cur, out = [0], [1], [1]
    for n in range(2 * N):
        nxt = [0] * (len(cur) + 2)
        for i, c in enumerate(cur):
            if i:
                nxt[i - 1] += 12 * i * c
                nxt[i + 1] -= 12 * i * c
            nxt[i + 1] += 2 * (4 * n + 1) * c
        k = 2 * n * (2 * n - 1)
        for i, c in enumerate(prev):
            nxt[i + 2] -= k * c
            nxt[i] -= 3 * k * c
        prev, cur = cur, nxt
        if n % 2:
            q, r = divmod(cur[0], 18 ** ((n + 1) // 2))
            assert r == 0
            out.append(q)
    return out


def vp(m, p):
    m, v = abs(m), 0
    while m and m % p == 0:
        m //= p
        v += 1
    return v


def unit(m, p):
    """the p-adic unit part of a nonzero rational, mod p"""
    a, b = m.numerator, m.denominator
    a //= p ** vp(a, p)
    b //= p ** vp(b, p)
    return a * pow(b, p - 2, p) % p


def bound(j, p):
    return vp(math.factorial(j), p) - vp(math.factorial(p * (j // (p + 1))), p)


def check(seq, p):
    """seq maps j to S(j + 1); counts for (171) at p, and C_p when the ratio is unique"""
    out = dict(rows=0, below=0, above=0, exact_ok=0, pairs=0, ctl_shift=0, ctl_pairs=0, ctl_raw=0, raw_pairs=0)
    R = {}
    for j, s in seq.items():
        s = Fraction(s)
        if s == 0:
            R[j] = 0
            continue
        out["rows"] += 1
        v = vp(s.numerator, p) - vp(s.denominator, p) - bound(j, p)
        out["below"] += v < 0
        out["above"] += v > 0
        t = j // (p + 1)
        R[j] = 0 if v > 0 else unit(s, p) * unit(Fraction(math.factorial(p * t)), p) \
            * pow(unit(Fraction(math.factorial(j)), p), p - 2, p) % p
    ratios = {R[j + p + 1] * pow(r, p - 2, p) % p for j, r in R.items() if r and j + p + 1 in R}
    out["pairs"] = sum(1 for j, r in R.items() if r and j + p + 1 in R)
    C = min(ratios) if len(ratios) == 1 else None
    for j in R:
        if seq[j]:
            out["exact_ok"] += (R[j] == 0) == (R.get(j % (p + 1), 0) == 0)
    live = sorted(j for j in seq if seq[j])
    step = math.gcd(*[b - a for a, b in zip(live, live[1:])])
    if C is not None:
        for j, r in R.items():
            if r and j + p + 1 + step in R:
                out["ctl_pairs"] += 1
                out["ctl_shift"] += (R[j + p + 1 + step] - C * r) % p == 0
            if seq[j] and seq.get(j + p + 1):
                out["raw_pairs"] += 1
                out["ctl_raw"] += (unit(Fraction(seq[j + p + 1]), p) - C * unit(Fraction(seq[j]), p)) % p == 0
    return out, C


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--top", type=int, default=600)
    ap.add_argument("--max-p", type=int, default=200)
    args = ap.parse_args()
    top = args.top
    primes = [p for p in range(3, args.max_p) if all(p % q for q in range(2, int(p ** 0.5) + 1))]

    b3, c3 = branches(top // 2)
    d4 = romik(top // 4)
    b7 = b_rec(top // 2, lambda c: c)
    m8 = mseq(top)
    seqs = [
        ("D = −3, b_n(0)", {2 * n + 1: b for n, b in enumerate(b3)}, lambda p: p % 3 == 2),
        ("D = −3, c_n(0)", {2 * n + 1: c for n, c in enumerate(c3)}, lambda p: p % 3 == 2),
        ("D = −4, Romik's d(n)", {4 * n: d for n, d in enumerate(d4)}, lambda p: p % 4 == 3),
        ("D = −7, B(2n + 1)", {2 * n: b for n, b in enumerate(b7)}, lambda p: p % 7 in (3, 5, 6)),
        ("D = −8, m(j) of (168)", dict(enumerate(m8)), lambda p: p % 8 in (5, 7)),
    ]
    for name, seq, inert in seqs:
        ps = [p for p in primes if inert(p)]
        tot = dict(rows=0, below=0, above=0, exact_ok=0, pairs=0, one=0, ctl_shift=0, ctl_pairs=0, ctl_raw=0,
                   raw_pairs=0)
        cs = []
        for p in ps:
            o, C = check(seq, p)
            for k in ("rows", "below", "above", "exact_ok", "pairs", "ctl_shift", "ctl_pairs", "ctl_raw", "raw_pairs"):
                tot[k] += o[k]
            tot["one"] += C is not None
            cs.append(f"{C} at {p}")
        print(f"(171) {name}, j ≤ {max(seq)}, {len(ps)} inert p < {args.max_p}: {tot['rows']} (j, p) with S ≠ 0; "
              f"below the bound at {tot['below']}, above at {tot['above']}, the exactness rule at {tot['exact_ok']}; "
              f"one ratio R(j + p + 1)/R(j) at {tot['one']} of {len(ps)} p, over {tot['pairs']} pairs; the next period "
              f"(control): {tot['ctl_shift']} of {tot['ctl_pairs']}; S for R (control): {tot['ctl_raw']} of "
              f"{tot['raw_pairs']}")
        print(f"      C_p: {', '.join(cs[:8])}")

    o = law173(primes, top)
    print(f"(173) in F_p[u] mod H_p((1 + u)/2), every prime 5 ≤ p < 102, n ≤ 3p: {o['poly']} of "
          f"{o['poly_tot']}; 2n + 2 for 2n + 1 (control): {o['c_n']}; P_(n+h) for P_(n+h+1) (control): {o['c_h']}")
    print(f"(173) at u = 0, the {o['inert']} p ≡ 3 mod 4 with 7 ≤ p < {args.max_p}, n + h + 1 ≤ {top}, rows with "
          f"p ∤ P_n(0): {o['pt']} of {o['pt_tot']}; 2n + 2 for 2n + 1 (control): {o['pt_ctl']}; p ∤ P_(h+1)(0) at "
          f"{o['nz']} of {o['inert']}")
    ends = []
    for p in [p for p in primes if p % 4 == 3 and (p * p + 3) // 4 + 20 <= len(d4)]:
        last = max(n for n in range(len(d4)) if d4[n] % p)
        ends.append(f"{p}: {last}, {d4[(p * p - 1) // 4] % p - p}")
    print(f"(173) d(n) mod p, n ≤ {len(d4) - 1}: the last n with p ∤ d(n), and d((p² − 1)/4) mod p, at p ≡ 3 mod 4; "
          f"⌈p²/4⌉ − 1 = (p² − 1)/4: {'; '.join(ends)}")


if __name__ == "__main__":
    main()
