"""Laws 5–6: the signs of A − 2B and C − 2D as Taylor coefficients of θ₃ and θ₄ at i, mod p.

With m = (p − 1)/4, T_f = ∂^m f(i)/(f(i)·θ₃(i)^(4m)), Romik's sequence d(n) = 2^(7n)·T_θ₃ at m = 2n (OEIS A317651)
and e(m) = 16^m·T_θ₄:

    (5) A − 2B ≡ −2·(−2)^((p−1)/8)·d((p−1)/8)   (mod p),  p ≡ 1 mod 8
    (6) C − 2D ≡ −2·2^(−(p−1)/4)·e((p−1)/4)    (mod p),  p ≡ 1 mod 4

Both sides are reduced to (−p/2, p/2), so a match fixes the integer with its sign. The script checks d against the
terms of A317651, the laws on Tunnell's side, and law (5) on the theta side: X_p = θ(τ_p)·p^(1/4)/(−β·(θ₃(i)/2)·G₄(π))
mod p, with the even twin for (6). Controls: (5) without (−2)^((p−1)/8); (6) with (2/p) for 2^(−(p−1)/4).

usage: uv run --with numpy --with mpmath python laws/lemniscatic_sign.py [--max 6000] [--theta-max 3000]
"""

import argparse

from common import isprime, legendre, sym_int
from square import TH3, TH4, beta, cases, gauss4, quartic, theta, tunnell
from taylor import A317651, LOG3, LOG4, at_i, sequences


def laws(p):
    """the right sides of (5) and (6) mod p, and the controls"""
    m = (p - 1) // 4
    t3, t4 = at_i(m, p, LOG3), at_i(m, p, LOG4)
    d = t3 * pow(2, 7 * m // 2, p) % p if m % 2 == 0 else None           # d(m/2) mod p
    e = t4 * pow(16, m, p) % p                                             # e(m) mod p
    odd = (sym_int(-2 * pow(-2, m // 2, p) * d, p), sym_int(-2 * d, p)) if d is not None else None
    even = (sym_int(-2 * pow(2, -m % (p - 1), p) * e, p), sym_int(-2 * legendre(2, p) * e, p))
    return odd, even


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=6000)
    ap.add_argument("--theta-max", type=int, default=3000)
    args = ap.parse_args()
    d, e, _, _ = sequences(40)
    print(f"# 2^(7n)·T_θ₃(i) at m = 2n equals Romik's d(n) at {sum(x == y for x, y in zip(d, A317651))} of the "
          f"{len(A317651)} terms of OEIS A317651; d = {', '.join(map(str, d[:7]))}, …; "
          f"e = {', '.join(map(str, e[:9]))}, …")
    c = dict(a=0, an=0, a0=0, a0n=0, ac=0, c=0, cn=0, c0=0, c0n=0, cc=0)
    for p in (p for p in range(13, args.max, 4) if isprime(p)):
        t, u = tunnell(p)
        odd, even = laws(p)
        if odd:
            key = "a" if t else "a0"
            c[key + "n"] += 1
            c[key] += odd[0] == t
            c["ac"] += bool(t) and odd[1] == t
        key = "c" if u else "c0"
        c[key + "n"] += 1
        c[key] += even[0] == u
        c["cc"] += bool(u) and even[1] == u
    print(f"(5) A − 2B at primes p ≡ 1 mod 8 below {args.max:,}: {c['a']} of {c['an']} with A ≠ 2B; p divides the "
          f"right side at {c['a0']} of the {c['a0n']} with A = 2B; without (−2)^((p−1)/8) (control): {c['ac']}")
    print(f"(6) C − 2D at primes p ≡ 1 mod 4 below {args.max:,}: {c['c']} of {c['cn']} with C ≠ 2D; p divides the "
          f"right side at {c['c0']} of the {c['c0n']} with C = 2D; with (2/p) for 2^(−(p−1)/4) (control): {c['cc']}")
    th = dict(x=0, xn=0, y=0, yn=0)
    for p, b, pi_ in cases(args.theta_max, True):
        if p < 13:
            continue
        G, be = gauss4(p, pi_) / p ** 0.25, beta(p, pi_)
        odd, even = laws(p)
        X = theta(p, b) / (TH3 / 2 * G * -(1j ** be))
        X2 = theta(p, b + p * p) / (TH4 / 2 * G * -(1j ** (be + quartic(lambda i: 2 * i, pi_, p))))
        if odd and abs(X) > 0.5:
            th["xn"] += 1
            th["x"] += (round(X.real) - odd[0]) % p == 0 and abs(X.imag) < 1e-6
        if abs(X2) > 0.5:
            th["yn"] += 1
            th["y"] += (round(X2.real) - even[0]) % p == 0 and abs(X2.imag) < 1e-6
    print(f"(5) theta side, primes p ≡ 1 mod 8 below {args.theta_max:,} with θ(τ_p) ≠ 0: X_p meets it at {th['x']} of "
          f"{th['xn']}; (6) its even twin at {th['y']} of {th['yn']} primes p ≡ 1 mod 4")


if __name__ == "__main__":
    main()
