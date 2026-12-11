"""Law 17: the twisted square roots B(1, p) over Q(√−7), mod p, from the untwisted B((p+1)/2).

ψ is the grössencharacter of Q(√−7) with ψ((α)) = (m/7)α for α = (m + n√−7)/2, and B(k) is Rodriguez Villegas and
Zagier's square root of L(ψ^(2k−1), k), with B(2n+1) = b_n(0) from their recursion (5). For p ≡ 1 mod 4 and each
quartic character χ mod p, F. Rodriguez Villegas's formula (RVZ §8) gives the square root B(1, p) of the twist by (·/p):

    B(1, p) = [Σ χ(n² + 7) θ½((n + √−7)/(2p)) + √p θ½(p z₇)] / (S(χ) G(χ) θ½(z₇)),   n ≡ 1 mod 16, n mod 16p,

with θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4), z₇ = (1 + √−7)/2, G(χ) the Gauss sum, and S(χ) = 2, 1 − i, 2i or 1 + i as
χ(7) = 1, i, −1 or −i. With m = (p − 1)/4, r² ≡ −1 mod p and χ(k) ≡ k^m once i ↦ r:

    (17) (−2)^m S(χ)(r) B(1, p) ≡ 2 B(2m + 1)   (mod p).

RVZ §7 gives B(2m + 1) = 2^(m−1) 7^m T_m, T_m = ∂^m θ½(z₇)/(θ½(z₇) Ω^(2m)), Ω = Γ(1/7)Γ(2/7)Γ(4/7)/(4π²); so (17) is
S(χ)(r) B(1, p) ≡ (−7)^m T_m. Checks: RVZ's table of B(1, p) and, by PARI, B(1, p)² against L(ψ ⊗ (·/p), 1) for p < 200;
T_m against b_m(0) for m ≤ 30; (17) at both characters. Control: B(2m − 1) for B(2m + 1).

usage: uv run --with numpy --with mpmath --with cypari2 python laws/rvz7.py [--max 1000]
"""

import argparse
from fractions import Fraction

import cypari2
import mpmath as mp

from common import isprime, legendre

RVZ = {5: 1, 13: -1, 17: -1, 29: -1, 37: 1, 41: 1, 53: 0, 61: 1, 73: 3, 89: 3, 97: -1, 101: -1, 109: -1, 113: 2,
       137: 1, 149: 0, 157: -3, 173: 1, 181: 1, 193: 0, 197: 0}               # RVZ §8, for one of the two χ


def b_rec(top, step):
    """b_0(0), …, b_top(0) from RVZ (5), 21 b_{k+1} = ((32kx − 56k + 42) − (x − 7)(64x − 7) d/dx) b_k
    − 2k(2k − 1)(11x + 7) b_{k−1}; step(c) reduces a coefficient (Fraction or mod p)"""
    prev, cur, out = [step(Fraction(1, 2))], [step(1)], [step(Fraction(1, 2)), step(1)]
    for k in range(1, top):
        new = [0] * (max(len(cur), len(prev)) + 2)
        for j, c in enumerate(cur):
            new[j + 1] += 32 * k * c
            new[j] += (42 - 56 * k) * c
            if j:                                          # −(64x² − 455x + 49)·j c x^(j−1)
                new[j + 1] -= 64 * j * c
                new[j] += 455 * j * c
                new[j - 1] -= 49 * j * c
        for j, c in enumerate(prev):
            new[j + 1] -= 22 * k * (2 * k - 1) * c
            new[j] -= 14 * k * (2 * k - 1) * c
        prev, cur = cur, [step(Fraction(c) / 21) for c in new]
        out.append(cur[0])
    return out[:top + 1]


def theta_half(z):
    s, n = mp.mpc(0), 1
    while True:
        t = mp.exp(mp.pi * 1j * n * n * z / 4)
        s += t
        if abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5) and n > 3:
            return s
        n += 2


def b1(p, r):
    """B(1, p) for the quartic character χ(k) ≡ k^((p−1)/4) with i ↦ r"""
    m = (p - 1) // 4
    ind = {pow(r, k, p): k for k in range(4)}

    def chi(a):
        return 0 if a % p == 0 else 1j ** ind[pow(a, m, p)]

    g = mp.fsum(chi(n) * mp.expjpi(mp.mpf(2 * n) / p) for n in range(1, p))
    s = {1: 2, 1j: 1 - 1j, -1: 2j, -1j: 1 + 1j}[chi(7)]
    s7 = mp.sqrt(7)
    num = mp.fsum(chi(n * n + 7) * theta_half(mp.mpc(n, s7) / (2 * p)) for n in range(1, 16 * p, 16))
    num += mp.sqrt(p) * theta_half(mp.mpc(p, p * s7) / 2)
    v = num / (s * g * theta_half(mp.mpc(1, s7) / 2))
    out = int(mp.nint(v.real))
    assert abs(v - out) < 1e-10, (p, r, v)
    return out


def taylor_check(top):
    """worst relative error of T_m = 2^(1−m) 7^(−m) b_m(0), m ≤ top"""
    mp.mp.dps = 60 + 3 * top
    b = b_rec(top, Fraction)
    assert all(x.denominator == 1 for x in b[1:])
    z = mp.mpc(1, mp.sqrt(7)) / 2
    d, n = [mp.mpc(0)] * (top + 1), 1
    while True:                                            # D^j θ½(z₇), D = (1/2πi) d/dz
        t = mp.exp(mp.pi * 1j * n * n * z / 4)
        if abs(t) * mp.mpf(n * n / 8 + 1) ** top < mp.mpf(10) ** (-mp.mp.dps):
            break
        for j in range(top + 1):
            d[j] += t
            t *= mp.mpf(n * n) / 8
        n += 2
    om = mp.gamma(mp.mpf(1) / 7) * mp.gamma(mp.mpf(2) / 7) * mp.gamma(mp.mpf(4) / 7) / (4 * mp.pi ** 2)
    y, worst = z.imag, mp.mpf(0)
    for m in range(top + 1):                               # Maass–Shimura ∂^m of weight ½
        dm = mp.fsum((-1) ** (m - j) * mp.binomial(m, j) * mp.rf(mp.mpf(1) / 2 + j, m - j)
                     * (4 * mp.pi * y) ** (j - m) * d[j] for j in range(m + 1))
        want = Fraction(2) ** (1 - m) / Fraction(7) ** m * b[m]
        worst = max(worst, abs(dm / (d[0] * om ** (2 * m)) - mp.mpf(want.numerator) / want.denominator) / abs(want))
    return worst, b


def lvalues(top):
    """L(ψ ⊗ (·/p), 1) over the predicted ((3 + (p/7))/2)(2π/√7)(Ω/√p) B(1, p)², by PARI on 49a1 twisted by p"""
    pari = cypari2.Pari()
    pari.set_real_precision(40)
    e = pari.ellinit([1, -1, 0, -2, -1])                   # y² + xy = x³ − x² − 2x − 1, L(e, s) = L(ψ, s)
    om = mp.gamma(mp.mpf(1) / 7) * mp.gamma(mp.mpf(2) / 7) * mp.gamma(mp.mpf(4) / 7) / (4 * mp.pi ** 2)
    worst, zeros, n = mp.mpf(0), 0, 0
    for p in (p for p in range(5, top, 4) if isprime(p)):
        lv = mp.mpf(str(pari.lfun(pari.ellinit(pari.elltwist(e, p)), 1)))
        b = b1(p, next(r for r in range(2, p) if r * r % p == p - 1))
        pred = (3 + legendre(p, 7)) * mp.pi / mp.sqrt(7) * om / mp.sqrt(p) * b * b
        n += 1
        if b:
            worst = max(worst, abs(lv / pred - 1))
        else:
            zeros += abs(lv) < 1e-20
    return n, worst, zeros


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1000)
    ap.add_argument("--taylor", type=int, default=30)
    args = ap.parse_args()
    worst, b = taylor_check(args.taylor)
    print(f"B(2m+1) = b_m(0): {', '.join(str(x) for x in b[:10])}, …")
    print(f"T_m = 2^(1−m) 7^(−m) b_m(0) for m ≤ {args.taylor}: worst relative error {mp.nstr(worst, 3)}")
    mp.mp.dps = 30
    c = {}
    table = big = 0
    for p in (p for p in range(5, args.max, 4) if isprime(p)):
        m = (p - 1) // 4
        bm = b_rec(m, lambda x: x.numerator * pow(x.denominator, -1, p) % p if isinstance(x, Fraction) else x % p)
        rhs, ctl = 2 * bm[m] % p, 2 * bm[m - 1] % p if m > 1 else None
        r0 = next(r for r in range(2, p) if r * r % p == p - 1)
        got = []
        for r in (r0, p - r0):
            v = b1(p, r)
            got.append(v)
            big = max(big, abs(v))
            k = next(k for k in range(4) if pow(r, k, p) == pow(7, m, p))          # χ(7) = i^k
            s = (2, 1 - r, 2 * r, 1 + r)[k]
            key = ("split" if legendre(-7, p) == 1 else "inert", v == 0)
            n, ok, bad = c.get(key, (0, 0, 0))
            lhs = pow(-2, m, p) * s * v
            c[key] = (n + 1, ok + ((lhs - rhs) % p == 0), bad + (ctl is not None and (lhs - ctl) % p == 0))
        if p in RVZ:
            assert RVZ[p] in got, (p, got, RVZ[p])
            table += 1
    print(f"B(1, p) matches RVZ's table at all {table} primes p < 200")
    n, worst, zeros = lvalues(200)
    print(f"L(ψ ⊗ (·/p), 1) = ((3 + (p/7))/2)(2π/√7)(Ω/√p) B(1, p)² at all {n} p ≡ 1 mod 4 below 200: worst relative "
          f"error {mp.nstr(worst, 3)} where B(1, p) ≠ 0; L = 0 at all {zeros} with B(1, p) = 0")
    print(f"largest |B(1, p)| below {args.max}: {big}")
    for kind in ("split", "inert"):
        n, ok, bad = c.get((kind, False), (0, 0, 0))
        z = c.get((kind, True), (0, 0, 0))
        print(f"(17) at {kind} p ≡ 1 mod 4 below {args.max}, both χ: {ok} of {n} with B(1, p) ≠ 0; "
              f"p | B(2m+1) at {z[1]} of {z[0]} with B(1, p) = 0; with B(2m−1) for B(2m+1) (control): {bad}")

if __name__ == "__main__":
    main()
