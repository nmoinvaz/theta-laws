"""Laws 24 and 25: the quartic twists y² = x³ ∓ px and y² = x³ ∓ p³x through quartic theta sums, and their Taylor
laws mod p.

For p ≡ 1 mod 8 prime, b even with b² ≡ −1 mod p², π = x + yi the primary prime with π | b − i, τ_p = (b + i)/(2p²) and
φ = (·/π)₄ the quartic residue symbol, φ(k) = i^j when k^((p−1)/4) ≡ r^j mod p, r ≡ i mod π. With m = (p−1)/8,
ϑ_φ(τ) = Σ_(k ∈ Z) φ(k)·e^(2πik²τ), and T^(n)_θ(i) the Taylor coefficients of taylor.py:

    (24) S = |ϑ_φ(τ_p)|²/(8·θ₃(i)²·p^(3/4)) and S' = |ϑ_φ̄(τ_p)|²/(8·θ₃(i)²·p^(1/4)) are squares
         ϑ_φ(τ_p)⁴ = −2⁶·θ₃(i)⁴·S²·π³,  ϑ_φ̄(τ_p)⁴ = −2⁶·θ₃(i)⁴·S'²·π
         U = ϑ_φ(τ_p)·ϑ_φ̄(τ_p)/(8·θ₃(i)²·π) is an integer, U² = S·S',  8U ≡ T^(m)_θ₃(i)·T^(3m)_θ₃(i)   (mod p)
         8S ≡ (2/p)₄·(m!/(3m)!)²·T^(3m)_θ₃(i)²,  8S' ≡ (2/p)₄·((3m)!/m!)²·T^(m)_θ₃(i)²   (mod p)
    (25) the same at τ_p + 1/2, with 2·θ₄(i)² for 8·θ₃(i)² and θ₄ for θ₃:
         S⁺ = |ϑ_φ(τ_p + 1/2)|²/(2·θ₄(i)²·p^(3/4)),  S'⁺ = |ϑ_φ̄(τ_p + 1/2)|²/(2·θ₄(i)²·p^(1/4)),
         fourth powers −2²·θ₄(i)⁴·S⁺²·π³ and −2²·θ₄(i)⁴·S'⁺²·π,  W = ϑ_φ·ϑ_φ̄/(2·θ₄(i)²·π) at τ_p + 1/2,
         2W ≡ T^(m)_θ₄(i)·T^(3m)_θ₄(i),  2S⁺ ≡ (2/p)₄·(m!/(3m)!)²·T^(3m)_θ₄(i)²,  2S'⁺ ≡ (2/p)₄·((3m)!/m!)²·T^(m)_θ₄(i)²

(2/p)₄ = 2^((p−1)/4) mod p. At p ≡ 9 mod 16 every term of (24) is zero. Below --lmax, PARI checks that S, S', S⁺ and
S'⁺ are the analytic orders of Ш, L(E, 1)/ellbsd(E), of y² = x³ − px, y² = x³ − p³x, y² = x³ + px and y² = x³ + p³x.

Controls: each S against the other curve's Ш, where the two differ; π̄ for π in the fourth powers and the products;
−T·T for T·T; the factorial ratio inverted.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/quartic.py [--max 6000] [--lmax 2000]
"""

import argparse
import math

import cypari2
import numpy as np

from common import isprime
from square import TH3, ggcd, primary
from taylor import LOG3, LOG4, at_i

TH4 = TH3 / 2 ** 0.25                                           # θ₄(i)⁴ = θ₃(i)⁴/2


def point(p):
    """the least even b with b² ≡ −1 mod p², and the primary π | b − i"""
    g = next(g for g in range(2, p) if pow(g, (p - 1) // 2, p) == p - 1)
    r, mod = pow(g, (p - 1) // 4, p), p * p
    r = (r - (r * r + 1) * pow(2 * r, -1, mod)) % mod
    b = min(c if c % 2 == 0 else c + mod for c in (r, mod - r))
    return b, primary(ggcd((b, -1), (p, 0)))


def theta(p, b, r, e, half):
    """Σ_(k ∈ Z) φ(k)^e·e^(2πik²τ) at τ = τ_p, or τ_p + 1/2, with φ(k) = i^j when k^((p−1)/4) ≡ r^j"""
    m2 = 2 * p * p
    pw = {pow(r, j, p): j for j in range(4)}
    j = np.array([pw[pow(x, (p - 1) // 4, p)] if x else -1 for x in range(p)])
    k = np.arange(1, 8 * p + 1, dtype=np.int64)
    ch = np.where(j[k % p] >= 0, 1j ** ((e * j[k % p]) % 4), 0)
    ph = (k * k % m2) * ((b + (p * p if half else 0)) % m2) % m2
    return 2 * np.sum(ch * np.exp(2j * np.pi * ph / m2) * np.exp(-np.pi * k.astype(float) ** 2 / (p * p)))


def square(x):
    return abs(x - round(x)) < 1e-6 and round(x) >= 0 and math.isqrt(round(x)) ** 2 == round(x)


def sha(pari, a):
    E = pari.ellinit([0, 0, 0, a, 0])
    return float(pari.lfun(E, 1)) / float(pari.ellbsd(E))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=6000)
    ap.add_argument("--lmax", type=int, default=2000)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.set_real_precision(30)
    keys = ("n", "sq", "ln", "l", "lc", "lc_n", "f", "fc", "f_n", "u", "uc", "t", "tc", "t_n", "s", "sc", "s_n",
            "z", "z_n")
    c = {(law, k): 0 for law in ("24", "25") for k in keys}
    n9 = z9 = 0
    vals = set()
    for p in (p for p in range(17, args.max, 8) if isprime(p)):
        b, pi_ = point(p)
        r = (-pi_[0] * pow(pi_[1], -1, p)) % p
        pi = complex(*pi_)
        m = (p - 1) // 8
        q4 = pow(2, 2 * m, p)
        k = math.factorial(3 * m) * pow(math.factorial(m), -1, p) % p
        for law, half, nrm, lin, sg in (("24", False, 8 * TH3 ** 2, LOG3, -1), ("25", True, 2 * TH4 ** 2, LOG4, 1)):
            C = {x: c[(law, x)] for x in keys}
            t1, t3 = theta(p, b, r, 1, half), theta(p, b, r, 3, half)
            S, S3 = abs(t1) ** 2 / (nrm * p ** 0.75), abs(t3) ** 2 / (nrm * p ** 0.25)
            C["n"] += 1
            C["sq"] += square(S) and square(S3)
            if p < args.lmax:
                h1, h3 = sha(pari, sg * p), sha(pari, sg * p ** 3)
                C["ln"] += 1
                C["l"] += abs(S - h1) < 1e-8 and abs(S3 - h3) < 1e-8
                if round(h1) != round(h3):
                    C["lc_n"] += 1
                    C["lc"] += abs(S - h3) < 1e-8 and abs(S3 - h1) < 1e-8
            S, S3 = round(S), round(S3)
            for s_, t, e in ((S, t1, 3), (S3, t3, 1)):
                if s_:
                    C["f_n"] += 1
                    C["f"] += abs(t ** 4 + nrm ** 2 * s_ ** 2 * pi ** e) < 1e-6 * abs(t) ** 4
                    C["fc"] += abs(t ** 4 + nrm ** 2 * s_ ** 2 * pi.conjugate() ** e) < 1e-6 * abs(t) ** 4
            U, Uc = t1 * t3 / (nrm * pi), t1 * t3 / (nrm * pi.conjugate())
            C["u"] += abs(U.imag) < 1e-6 and abs(U.real - round(U.real)) < 1e-6 and round(U.real) ** 2 == S * S3
            C["uc"] += abs(Uc.imag) < 1e-6 and abs(Uc.real - round(Uc.real)) < 1e-6 and S * S3 > 0
            u = round(U.real)
            x1, x3 = at_i(m, p, lin), at_i(3 * m, p, lin)
            f = 8 if law == "24" else 2
            if u:
                C["t_n"] += 1
                C["t"] += (f * u - x1 * x3) % p == 0
                C["tc"] += (f * u + x1 * x3) % p == 0
            for s_, x, kk in ((S, x3, pow(k, -1, p)), (S3, x1, k)):
                if s_:
                    C["s_n"] += 1
                    C["s"] += (f * s_ - q4 * kk * kk * x * x) % p == 0
                    C["sc"] += (f * s_ - q4 * pow(kk, -2, p) * x * x) % p == 0
                else:
                    C["z_n"] += 1
                    C["z"] += x % p == 0
            for x in keys:
                c[(law, x)] = C[x]
            if law == "24":
                vals.add(S)
            if law == "24" and p % 16 == 9:
                n9 += 1
                z9 += S == S3 == 0
    print(f"# primes p ≡ 1 mod 8 below {args.max:,}: {c[('24', 'n')]}")
    for law, pt, cv, T in (("24", "τ_p", ("x³ − px", "x³ − p³x"), "θ₃"),
                           ("25", "τ_p + 1/2", ("x³ + px", "x³ + p³x"), "θ₄")):
        C = {x: c[(law, x)] for x in keys}
        f = 8 if law == "24" else 2
        print(f"({law}) at {pt}: S and S' squares at {C['sq']} of {C['n']}; the analytic orders of Ш of y² = {cv[0]} "
              f"and y² = {cv[1]} by PARI at {C['l']} of the {C['ln']} below {args.lmax:,}; swapped (control) at "
              f"{C['lc']} of the {C['lc_n']} where the two differ")
        print(f"({law}) ϑ_φ⁴ = −(norm)²·S²·π³ and ϑ_φ̄⁴ = −(norm)²·S'²·π at {C['f']} of the {C['f_n']} nonzero; with π̄ "
              f"(control) at {C['fc']}")
        print(f"({law}) the product an integer with square S·S' at {C['u']} of {C['n']}; with π̄ (control) at "
              f"{C['uc']}. {f}·product ≡ T^(m)_{T}·T^(3m)_{T} mod p at {C['t']} of the {C['t_n']} nonzero; "
              f"with −T·T (control) at {C['tc']}")
        print(f"({law}) {f}S, {f}S' ≡ (2/p)₄·(factorial ratio)²·T² mod p at {C['s']} of the {C['s_n']} nonzero; "
              f"p divides T at {C['z']} of the {C['z_n']} zeros; ratio inverted (control) at {C['sc']}")
    print(f"(24) S = S' = 0 at {z9} of the {n9} primes p ≡ 9 mod 16; S takes the values {sorted(vals)}")


if __name__ == "__main__":
    main()
