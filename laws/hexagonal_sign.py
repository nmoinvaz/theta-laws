"""Laws 11–12: the signs of M_p and M'_p as Taylor coefficients of θ₄ and θ₃ at √−3, mod p.

For p ≡ 1 mod 12, M_p and M'_p are the integers of laws 9 and 10 (laws/hexagonal.py), read off the theta values:
M_p/√c₂ = θ(τ)/(2√3·θ₄(√−3)·(2/𝔓)₁₂·Q_q·√c₂) with c₂ = 3 at p ≡ 1 mod 8 and 1 otherwise, and
M'_p = θ(τ + ½)/(2·θ₃(√−3)·(2/q)₃·Q_q). With m = (p − 1)/4, i ≡ ((p − 1)/2)!, T_f = ∂^m f(√−3)/(f(√−3)·θ₃(√−3)^(4m)),
w(k) = (16√3)^(3k)·T_θ₄ at m = 3k and s(m) = (32√3)^m·T_θ₃, integers:

    (11) 6·M_p/√3 ≡ (−3)^((p−1)/8)·w((p−1)/12)   (mod p),  p ≡ 1 mod 24,
         2i·M_p   ≡ (−3)^((p−5)/8)·w((p−1)/12)   (mod p),  p ≡ 13 mod 24,
    (12) 2·M'_p ≡ (2/p)·(−(2ω + 1))^((p−1)/4)·s((p−1)/4)   (mod q).

Controls: (11) without the power of −3; (12) with ω read mod q̄.

usage: uv run --with numpy --with mpmath python laws/hexagonal_sign.py [--max 3000]
"""

import argparse
import cmath
import math

from common import isprime, legendre, sym_int
from hexagon import S3, T3, T4, W, half_product, omega_mod, prime_over, theta
from taylor import LOG3, LOG4, at_r3, sequences


def integers(p, b):
    """M_p/√c₂ and M'_p at (p, b), with ω mod q, or None where one is not a real integer"""
    q = prime_over(p, b)
    w = omega_mod(q, p)
    beta = math.factorial((p - 1) // 2) % p
    z12 = [pow(-beta * w % p, j, p) for j in range(12)]                    # ζ₁₂ ≡ −βω mod 𝔓
    k2 = z12.index(pow(2, (p - 1) // 12, p))
    Q = half_product(p, q)
    c2 = 3 if p % 8 == 1 else 1
    m = theta(p, b) / (2 * S3 * T4 * Q * cmath.exp(1j * math.pi * k2 / 6) * math.sqrt(c2))
    c3 = W ** [1, w, w * w % p].index(pow(2, (p - 1) // 3, p))            # (2/q)₃
    mh = theta(p, b, half=True) / (2 * T3 * c3 * Q)
    ok = all(abs(v.imag) < 1e-6 and abs(v.real - round(v.real)) < 1e-6 for v in (m, mh))
    return (round(m.real), round(mh.real), w) if ok else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    args = ap.parse_args()
    _, _, s, w = sequences(24)
    print(f"# w = {', '.join(map(str, w[:5]))}, …; s = {', '.join(map(str, s[:7]))}, …")
    c = dict(rows=0, real=0, a=0, an=0, a0=0, a0n=0, ac=0, h=0, hn=0, h0=0, h0n=0, hc=0)
    for p in (p for p in range(13, args.max, 12) if isprime(p)):
        m = (p - 1) // 4
        s3 = next(x for x in range(2, p) if x * x % p == 3)
        wk = at_r3(m, p, s3, LOG4) * pow(16 * s3, m, p) % p                 # w(m/3) mod p
        sm = at_r3(m, p, s3, LOG3) * pow(32 * s3, m, p) % p                 # s(m) mod p
        i = math.factorial((p - 1) // 2) % p
        for j, b in enumerate(b for b in range(1, 2 * p * p, 2) if (b * b + 3) % (4 * p * p) == 0):
            c["rows"] += 1
            got = integers(p, b)
            if got is None:
                continue
            c["real"] += 1
            mp_, mh, wq = got
            if j == 0:
                if p % 24 == 1:
                    rhs, ctl = sym_int(pow(-3, (p - 1) // 8, p) * wk * pow(6, -1, p), p), sym_int(wk * pow(6, -1, p), p)
                else:
                    inv = pow(2 * i, -1, p)
                    rhs, ctl = sym_int(pow(-3, (p - 5) // 8, p) * wk * inv, p), sym_int(wk * inv, p)
                key = "a" if mp_ else "a0"
                c[key + "n"] += 1
                c[key] += rhs == mp_
                c["ac"] += bool(mp_) and ctl == mp_
            half = pow(2, -1, p) * legendre(2, p) * sm
            rhs = sym_int(half * pow(-(2 * wq + 1), m, p), p)
            ctl = sym_int(half * pow(-(2 * (p - 1 - wq) + 1), m, p), p)            # ω mod q̄ is −1 − ω mod q
            key = "h" if mh else "h0"
            c[key + "n"] += 1
            c[key] += rhs == mh
            c["hc"] += bool(mh) and ctl == mh
    print(f"# (p, b) for primes p ≡ 1 mod 12 below {args.max:,}: {c['rows']}; M_p/√c₂ and M'_p real integers at "
          f"{c['real']}")
    print(f"(11) M_p: {c['a']} of {c['an']} primes with M_p ≠ 0; p divides the right side at {c['a0']} of the "
          f"{c['a0n']} with M_p = 0; without the power of −3 (control): {c['ac']}")
    print(f"(12) M'_p: {c['h']} of {c['hn']} pairs (p, b) with M'_p ≠ 0; p divides the right side at {c['h0']} of the "
          f"{c['h0n']} with M'_p = 0; with ω mod q̄ (control): {c['hc']}")


if __name__ == "__main__":
    main()
