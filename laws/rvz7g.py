"""Law 51: RVZ's B(1, p) with its sign, at every prime p ≡ 1 mod 4, as a difference of Dombrowsky's ternary counts.

B(1, p) is Rodriguez Villegas's square root of the twist by (·/p) in (17), from a quartic character χ mod p:

    B(1, p) = [Σ χ(n² + 7) θ½((n + √−7)/(2p)) + √p θ½(p z₇)] / (S(χ) G(χ) θ½(z₇)),   n ≡ 1 mod 16, n mod 16p,

with θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4), z₇ = (1 + √−7)/2, G(χ) the Gauss sum, and S(χ) = 2, 1 − i, 2i or 1 + i as
χ(7) = 1, i, −1 or −i. RVZ found no weight 3/2 form with these coefficients. With Dombrowsky's forms of (45),

    Q₄ = 28x² + y² + 14z² + 14xz,                Q₇ = 49x² + 2y² + 4z² + 2yz,
    Q₁₂ = 12x² + 3y² + 12z² + 2xy + 10xz + 2yz,  Q₁₃ = 17x² + 5y² + 5z² + 2xy − 2xz + 4yz,

let D(p) = r_Q₄(p) − r_Q₇(p) at (p/7) = 1 and r_Q₁₂(p) − r_Q₁₃(p) at (p/7) = −1. Then

    (51) B(1, p) = ε D(p)/k,   k = (3 + (p/7)) (3 − (2/p))/2,

with ε = ±1 fixed mod p, for χ(x) ≡ x^((p−1)/4) once i ↦ r, by

    ε S(χ)(r) ≡ 2 (2/p) χ(2) χ(s)⁻¹ λ^((p−1)/2)                                   at (p/7) = 1
    ε S(χ)(r) = (−1)^⌊(p−1)/8⌋ χ(7)^[p ≡ 5 mod 8] χ(2) λ^((p+1)/2) Ψ₈(√−7)⁻¹       at (p/7) = −1

At (p/7) = 1, s is either root of s² ≡ −7 mod p and λ = (1 + s)/2. At (p/7) = −1 the line is in F_p[√−7], the field
of p² elements, with λ = (1 + √−7)/2 and Ψ₈(x) = x^((p²−1)/8), the character of order 8 whose restriction to F_p* is
χ^((p+1)/2). Both lines are unchanged by √−7 ↦ −√−7. So the sign is a residue symbol of √−7 at the prime over p of
Q(√−7), of order 4 at split p and 8 at inert p, not a congruence on p.

The script computes B(1, p) from the sum, with numpy, for both χ, and r_Q(p) from the theta series of the four forms,
at every prime p ≡ 1 mod 4 below --max.

Controls: the other class's forms for D(p); at (p/7) = 1, χ(s) for χ(s)⁻¹, and without λ^((p−1)/2); at (p/7) = −1,
Ψ₈(3√−7) for Ψ₈(√−7), without χ(7)^[p ≡ 5 mod 8], and without (−1)^⌊(p−1)/8⌋.

usage: uv run --with numpy python laws/rvz7g.py [--max 20000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime, legendre

S7 = math.sqrt(7)
FORMS = {                                                               # a x² + b y² + c z² + d xy + e xz + f yz
    "Q4": (28, 1, 14, 0, 14, 0), "Q7": (49, 2, 4, 0, 0, 2),
    "Q12": (12, 3, 12, 2, 10, 2), "Q13": (17, 5, 5, 2, -2, 4),
}


def half(z, top=2000):
    """θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4)"""
    n = np.arange(1, top, 2).astype(float)
    return complex(np.sum(np.exp(1j * np.pi * n * n * z / 4)))


def primary(p):
    """the two primary μ = a + bi of norm p: a odd, b even, a + b ≡ 1 mod 4, one per conjugate pair"""
    a = next(a for a in range(1, math.isqrt(p) + 1, 2) if math.isqrt(p - a * a) ** 2 == p - a * a)
    b = math.isqrt(p - a * a)
    return [(sa * a, sb * b) for sa, sb in itertools.product((1, -1), repeat=2) if (sa * a + sb * b) % 4 == 1]


def count(form, p):
    """r_Q(p), the number of (x, y, z) with Q(x, y, z) = p"""
    a, b, c, d, e, f = form
    G = np.array([[a, d / 2, e / 2], [d / 2, b, f / 2], [e / 2, f / 2, c]])
    Gi = np.linalg.inv(G)
    B = [math.isqrt(int(p * Gi[i, i])) + 2 for i in range(3)]           # |x_i| ≤ √(p (G⁻¹)_ii) on Q ≤ p
    Y, Z = np.meshgrid(np.arange(-B[1], B[1] + 1), np.arange(-B[2], B[2] + 1), indexing="ij")
    Y, Z = Y.ravel(), Z.ravel()
    base = b * Y * Y + c * Z * Z + f * Y * Z
    return int(sum(np.count_nonzero(a * x * x + d * x * Y + e * x * Z + base == p) for x in range(-B[0], B[0] + 1)))


def mul(u, v, p):
    """product in F_p[t]/(t² + 7)"""
    return ((u[0] * v[0] - 7 * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def pw(u, e, p):
    out = (1, 0)
    e %= p * p - 1
    while e:
        if e & 1:
            out = mul(out, u, p)
        u = mul(u, u, p)
        e >>= 1
    return out


def b1(p):
    """B(1, p) at both χ = (·/μ)₄, as (r, B), r ≡ i mod μ, and the largest distance to an integer"""
    Z7 = (1 + 1j * S7) / 2
    n = np.arange(1, 16 * p, 16, dtype=np.int64)
    k = np.arange(1, (int(math.sqrt(40 * p)) | 1) + 1, 2, dtype=np.int64)
    w = np.exp(-np.pi * S7 * k.astype(float) ** 2 / (8 * p))
    vals = np.empty(len(n), dtype=complex)                              # θ½((n + √−7)/(2p))
    for i in range(0, len(n), 2048):
        ph = np.outer(n[i:i + 2048], k * k) % (16 * p)
        vals[i:i + 2048] = (np.exp(2j * np.pi * ph / (16 * p)) * w).sum(axis=1)
    corr = math.sqrt(p) * half(p * Z7)
    out, err = [], 0.0
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = np.array([0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)])
        G = complex(np.sum(chi[1:] * np.exp(2j * np.pi * np.arange(1, p) / p)))
        S = {1: 2, 1j: 1 - 1j, -1: 2j, -1j: 1 + 1j}[chi[7 % p]]
        B = (complex(np.sum(chi[(n * n + 7) % p] * vals)) + corr) / (S * G * half(Z7))
        err = max(err, abs(B - round(B.real)))
        out.append((r, round(B.real)))
    return out, err


def tally(p):
    """the counters of main at one prime p"""
    c = Counter()
    split = legendre(p, 7) == 1
    cls = "split" if split else "inert"
    two = legendre(2, p)
    k = (3 + legendre(p, 7)) * (3 - two) // 2
    D = count(FORMS["Q4"], p) - count(FORMS["Q7"], p)
    D2 = count(FORMS["Q12"], p) - count(FORMS["Q13"], p)
    if not split:
        D, D2 = D2, D
    vals, err = b1(p)
    c["err"] = err
    m = (p - 1) // 4
    i2 = pow(2, -1, p)
    for r, B in vals:
        c[cls] += 1
        c[cls, "zero"] += B == 0
        c[cls, "D"] += B * k == D or B * k == -D
        c[cls, "D other"] += B * k == D2 or B * k == -D2
        if B == 0 or abs(B * k) != abs(D):
            continue
        eps = B * k // D
        chi = lambda x: pow(x % p, m, p)                                # noqa: E731
        S = {1: 2, r: 1 - r, p - 1: 2 * r, p - r: 1 + r}[chi(7)] % p
        lhs = eps * S % p
        c[cls, "sign"] += 1
        if split:
            s = next(x for x in range(p) if (x * x + 7) % p == 0)
            for t in (s, p - s):
                lam = (1 + t) * i2 % p
                base = 2 * two * chi(2) % p
                inv, lp = pow(chi(t), -1, p), pow(lam, (p - 1) // 2, p)
                c[cls, "law"] += lhs == base * inv * lp % p
                c[cls, "χ(s)"] += lhs == base * chi(t) * lp % p
                c[cls, "no λ"] += lhs == base * inv % p
        else:
            for sg in (1, p - 1):
                lam = (i2, sg * i2 % p)
                core = mul((chi(2), 0), pw(lam, (p + 1) // 2, p), p)
                psi = pw((0, sg), (p * p - 1) // 8, p)
                u8 = (-1) ** ((p - 1) // 8)
                u7 = chi(7) if p % 8 == 5 else 1
                c[cls, "law"] += (lhs, 0) == mul(mul(core, (u8 * u7 % p, 0), p), pw(psi, -1, p), p)
                psi3 = pw((0, 3 * sg % p), (p * p - 1) // 8, p)
                c[cls, "Ψ₈"] += (lhs, 0) == mul(mul(core, (u8 * u7 % p, 0), p), pw(psi3, -1, p), p)
                c[cls, "no χ(7)"] += (lhs, 0) == mul(mul(core, (u8 % p, 0), p), pw(psi, -1, p), p)
                c[cls, "no (−1)"] += (lhs, 0) == mul(mul(core, (u7, 0), p), pw(psi, -1, p), p)
    c[cls, "primes"] += 1
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(5, args.max, 4) if isprime(p)][::-1]
    with multiprocessing.Pool(args.jobs) as pool:
        parts = pool.map(tally, ps, chunksize=1)
    err = max(x["err"] for x in parts)
    c = sum(parts, Counter())
    print(f"# primes p ≡ 1 mod 4 below {args.max:,}, both quartic characters; B(1, p) within {err:.1e} of an integer")
    for cls, forms, other in (("split", "Q₄, Q₇", "Q₁₂, Q₁₃"), ("inert", "Q₁₂, Q₁₃", "Q₄, Q₇")):
        print(f"(51) (p/7) = {1 if cls == 'split' else -1}, {c[cls, 'primes']} p: |B(1, p)| = |D(p)|/k from {forms} at "
              f"{c[cls, 'D']} of {c[cls]} (p, χ), B(1, p) = 0 at {c[cls, 'zero']}; from {other} (control) at "
              f"{c[cls, 'D other']}")
    n = c["split", "sign"]
    print(f"(51) (p/7) = 1: the sign at {c['split', 'law']} of {2 * n} (p, χ, s) with B(1, p) ≠ 0; χ(s) for χ(s)⁻¹ "
          f"(control) at {c['split', 'χ(s)']}; without λ^((p−1)/2) (control) at {c['split', 'no λ']}")
    n = c["inert", "sign"]
    print(f"(51) (p/7) = −1: the sign at {c['inert', 'law']} of {2 * n} (p, χ, √−7); Ψ₈(3√−7) for Ψ₈(√−7) (control) "
          f"at {c['inert', 'Ψ₈']}; without χ(7)^[p ≡ 5 mod 8] (control) at {c['inert', 'no χ(7)']}; without "
          f"(−1)^⌊(p−1)/8⌋ (control) at {c['inert', 'no (−1)']}")


if __name__ == "__main__":
    main()
