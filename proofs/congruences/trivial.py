"""
The split primes where Theorem C's Euler factor vanishes mod p, as Theorem C* of congruences-4.md treats them.

For φ = χ β with χ odd of order n mod 𝔭 = (π), Tr π = a, and i_p(χ) = ω^s, the factor is 1 − a^(s−1) mod p. Where
it vanishes, the trivial zeros of the family sit at the characters of p-power order up to p^e, with

    e = v_p(u − ω(a)) − 1,

u the unit root of x² − a x + p, which is i_p(π), and ω(a) the Teichmüller lift. The script lists, for each field,

- the (p, n) with a vanishing factor for some odd χ^e, n = 2 below --max and 3 ≤ n ≤ 48 below --max-n, and those
  with e > 0;
- the same count for even χ with ε = χ_E, the case of (63), at d ≥ 7;
- (53) itself at the primes with Tr π = ±1 below --check, where U(p) and e_k come from laws/heegner.py.

usage: uv run --with numpy python proofs/congruences/trivial.py [--max 50000] [--max-n 3000] [--check 20000]
"""
import argparse
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))
from common import isprime, legendre                                    # noqa: E402
from heegner import CURVES, eis, eta2, lval                             # noqa: E402

FIELDS = (2, 7, 11, 19, 43, 67, 163)


def trace(d, p):
    """|Tr π| for 𝔭 = (π) over p, from 4p = a² + d b², or p = A² + 2B² at d = 2"""
    if d == 2:
        for b in range(1, math.isqrt(p // 2) + 1):
            t = p - 2 * b * b
            if math.isqrt(t) ** 2 == t:
                return 2 * math.isqrt(t)
    for b in range(1, math.isqrt(4 * p // d) + 1):
        t = 4 * p - d * b * b
        if math.isqrt(t) ** 2 == t:
            return math.isqrt(t)
    return None


def depth(a, p):
    """e = v_p(u − ω(a)) − 1, capped at 2, with u the unit root of x² − a x + p"""
    m = p ** 4
    u = a % m
    for _ in range(4):                                                  # Newton on x² − a x + p
        u = (u - (u * u - a * u + p) * pow(2 * u - a, -1, m)) % m
    w = pow(a, p ** 3, m)                                               # Teichmüller lift mod p⁴
    x, v = (u - w) % m, 0
    while x % p == 0 and v < 4:
        x //= p
        v += 1
    return v - 1


def chi_e(a, d):
    """χ_E(π) = (a/d)(2/d), as π ≡ a/2 mod √−d"""
    return legendre(a, d) * legendre(2, d)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max-n", type=int, default=3000)
    ap.add_argument("--check", type=int, default=20000)
    args = ap.parse_args()
    bad = 0
    for d in FIELDS:
        odd, even, deep, ones = [], [], [], []
        for p in range(5, args.max):
            if p == d or not isprime(p) or legendre(-d, p) != 1:
                continue
            a = trace(d, p)
            for n in range(2, 49 if p < args.max_n else 3):
                if (p - 1) % n or n >= p - 1:
                    continue
                es = [e for e in range(1, n) if math.gcd(e, n) == 1]
                if ((p - 1) // n) % 2:                                  # χ odd, ε = 1
                    if any(pow(a, e * (p - 1) // n - 1, p) == 1 for e in es):
                        dp = depth(a, p)
                        odd.append((p, n))
                        if dp > 0:
                            deep.append((p, n, dp))
                        if n == 2:
                            ones.append(p)
                            bad += a != 1 or dp != 0                    # n = 2: only Tr π = ±1, with e = 0
                elif d != 2:                                            # χ even, ε = χ_E
                    if any((1 - chi_e(a, d) * pow(a, e * (p - 1) // n - 1, p)) % p == 0 for e in es):
                        even.append((p, n))
        print(f"d = {d}: vanishing factors with χ odd at {len(odd)} (p, n), with e > 0 at {deep or 'none'};"
              f" at n = 2, Tr π = ±1 and e = 0 at p = {ones}")
        if d != 2:
            print(f"  with χ even and ε = χ_E, the case of (63), at {len(even)} (p, n): {even[:12]}")
        if d in CURVES and ones:
            _, c4, c6 = CURVES[d]
            cc = (d + 1) // 4
            res = []
            for p in (q for q in ones if q < args.check):
                k = (p + 1) // 2
                r = next(x for x in range(p) if (x * x - x + cc) % p == 0)
                L, _ = lval(d, p, r)
                U = round(p ** 0.25 * abs(L) / (math.pi * eta2(d)))
                ek = eis(p, k, c4, c6)
                holds = U * U % p == pow(-d % p, -(k // 2), p) * ek * ek % p
                bad += not holds
                res.append(f"{p}: U = {U}, {'holds' if holds else 'FAILS'}")
            print(f"  (53) at Tr π = ±1 below {args.check}: " + "; ".join(res))
    print("all checks hold" if bad == 0 else f"FAILURE at {bad}")


if __name__ == "__main__":
    main()
