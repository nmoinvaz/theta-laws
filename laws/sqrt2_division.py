"""Laws 160–162: products of the λ-division values of y² = x³ + 4x² + 2x over Q(√−2).

E is y² = x³ + 4x² + 2x, of conductor 256 with CM by Z[√−2], and its 2-torsion is (0, 0) and (e₁, 0), (e₂, 0) with
e₁ = −2 + √2, e₂ = −2 − √2. Let n be odd and squarefree with every prime p | n split in K = Q(√−2), b² ≡ −2 mod n², and
λ = x + y√−2 the divisor of b − √−2 of norm n with x ≡ 1 or 3 mod 8, as in laws/sqrt2.py. E[λ] is cyclic of order n.
Let m = (n − 1)/2 and let the products run over the m classes of (E[λ] ∖ 0)/±, on which x is defined.

    (160) R = Π x(P):          R λ = σ 2^((n−1)/4), with σ of law (158): (−1)^((n−1)/8) at n ≡ 1 mod 8 and −iχ₋₄(y)
          at n ≡ 3 mod 8. So R λ = ±(√−2)^m, with sign (−1)^((n−1)/8) at n ≡ 1 mod 8 and (b/n) = −χ₋₄(y) at n ≡ 3 mod 8.
    (161) R₁ = Π (x(P) − e₁):  R₁ λ = χ₈(x) ζ₈^(−xy) 2^m ε^(−⌈(n−1)/4⌉),  ε = 1 + √2,  ζ₈ = e^(iπ/4)
    (162) R₃ = Π (x(P) + √2):  R₃ λ = s ζ₁₆^(xy) 2^(5(n−1)/8) ε^(−⌈(n−1)/4⌉/2),  ζ₁₆ = e^(iπ/8), with positive
          real roots, s = (−1)^((n−1)/8) at n ≡ 1 mod 8 and 1 at n ≡ 3 mod 8

R₂ = Π (x(P) − e₂) is the conjugate of R₁, and Π (x(P) − √2) of R₃, under √2 → −√2, which fixes √−2. The points with
x = −√2 are the Q with √−2 Q = (e₁, 0), so 2Q = (0, 0). At primes p ≡ 1 mod 8, R₃ ≡ R modulo every prime 𝔓 above λ,
so (160) and (162) give (8/ε)^((p−1)/8) ≡ ζ₈^(−xy/2) mod 𝔓, with ζ₈ ≡ (√2 + √−2)/2 and √−2 ≡ −x/y; the script checks
this at both 𝔓 for both λ at every p ≡ 1 mod 8 below 20,000.

Controls: λ̄ for λ in all three; σ = 1 in (160); in (161), no χ₈(x), ζ₈^(xy) for ζ₈^(−xy), and ⌊(n−1)/4⌋ for
⌈(n−1)/4⌉; in (162), ζ₁₆^(−xy), s = 1, and ⌊(n−1)/4⌋ for ⌈(n−1)/4⌉; ζ₈^(xy/2) in the octic congruence.

usage: uv run --with numpy --with cypari2 python laws/sqrt2_division.py [--max 1500]
"""

import argparse
import math

import cypari2

from sqrt2 import chi4, lam, moduli, roots


def chi8(m):
    return 1 if m % 8 in (1, 7) else -1


def octic(pari, top):
    """(8/ε)^((p−1)/8) against ζ₈^(∓xy/2) mod 𝔓 at p ≡ 1 mod 8 below top, both λ = ±x + y√−2 and both √2 mod p"""
    rows = good = ctl = 0
    for p in map(int, pari(f"select(q -> q % 8 == 1, primes([3, {top}]))")):
        y = next(y for y in range(1, math.isqrt(p // 2) + 1) if math.isqrt(p - 2 * y * y) ** 2 == p - 2 * y * y)
        x = math.isqrt(p - 2 * y * y)
        s0 = int(pari(f"lift(sqrt(Mod(2, {p})))"))
        for xx, yy in ((x, y), (x, -y)):
            beta = -xx * pow(yy, -1, p) % p
            for s in (s0, p - s0):
                z8 = (s + beta) * pow(2, -1, p) % p
                lhs = pow(8 * pow(1 + s, -1, p), (p - 1) // 8, p)
                rows += 1
                good += lhs == pow(z8, (-xx * yy // 2) % 8, p)
                ctl += lhs == pow(z8, (xx * yy // 2) % 8, p)
    return rows, good, ctl


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1500)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9, silent=True)
    pari.set_real_precision(60)
    pari("E = ellinit([0, 4, 0, 2, 0]); w2 = E.omega[2]; e1 = -2 + sqrt(2); z8 = exp(I*Pi/4); z16 = exp(I*Pi/8)")
    pari("eps = 1 + sqrt(2)")

    def ok(lhs, rhs):
        """lhs = rhs to 40 digits"""
        return bool(pari(f"r = {rhs}; abs({lhs} - r) < 1e-40 * abs(r)"))

    # the period lattice is w2 Z[√−2]
    lat = pari("E.omega[1] / w2 - sqrt(-2)")
    keys = ["rows", "r", "r_conj", "r_one", "r1", "r1_conj", "r1_chi", "r1_zeta", "r1_floor",
            "r3", "r3_conj", "r3_zeta", "r3_one", "r3_floor"]
    tot = {cls: dict.fromkeys(keys, 0) for cls in (1, 3)}
    nums = {cls: [0, 0] for cls in (1, 3)}
    for composite in (False, True):
        for n, fs in moduli(args.max, composite):
            cls = n % 8
            nums[cls][composite] += 1
            for b in roots(n):
                x, y = lam(n, b)
                m = (n - 1) // 2
                pari(f"lc = ({x}) + ({y})*sqrt(-2); lb = conj(lc); X = vector({m}, k, ellztopoint(E, k*w2/lc)[1])")
                pari("R = prod(k = 1, #X, X[k]); R1 = prod(k = 1, #X, X[k] - e1); R3 = prod(k = 1, #X, X[k] + sqrt(2))")
                sig = f"(-1)^{(n - 1) // 8}" if cls == 1 else f"(-I*{chi4(y)})"
                k = (n + 2) // 4
                r1 = f"{chi8(x)} * z8^({-x * y}) * 2^{m} * eps^(-{k})"
                t = tot[cls]
                t["rows"] += 1
                t["r"] += ok("R*lc", f"{sig}*2^({n - 1}/4)")
                t["r_conj"] += ok("R*lb", f"{sig}*2^({n - 1}/4)")
                t["r_one"] += ok("R*lc", f"2^({n - 1}/4)")
                t["r1"] += ok("R1*lc", f"{r1}")
                t["r1_conj"] += ok("R1*lb", f"{r1}")
                t["r1_chi"] += ok("R1*lc", f"z8^({-x * y}) * 2^{m} * eps^(-{k})")
                t["r1_zeta"] += ok("R1*lc", f"{chi8(x)} * z8^({x * y}) * 2^{m} * eps^(-{k})")
                t["r1_floor"] += ok("R1*lc", f"{chi8(x)} * z8^({-x * y}) * 2^{m} * eps^(-{(n - 1) // 4})")
                s3 = f"(-1)^{(n - 1) // 8}" if cls == 1 else "1"
                mag = f"2^({5 * (n - 1)}/8) * eps^(-{k}/2)"
                t["r3"] += ok("R3*lc", f"{s3} * z16^({x * y}) * {mag}")
                t["r3_conj"] += ok("R3*lb", f"{s3} * z16^({x * y}) * {mag}")
                t["r3_zeta"] += ok("R3*lc", f"{s3} * z16^({-x * y}) * {mag}")
                t["r3_one"] += ok("R3*lc", f"z16^({x * y}) * {mag}")
                t["r3_floor"] += ok("R3*lc", f"{s3} * z16^({x * y}) * 2^({5 * (n - 1)}/8) * eps^(-{(n - 1) // 4}/2)")
    print(f"# E = y² = x³ + 4x² + 2x; period lattice ω₂ Z[√−2] to {abs(complex(lat)):.0e}")
    for cls in (1, 3):
        t = tot[cls]
        pr, co = nums[cls]
        print(f"n ≡ {cls} mod 8 below {args.max:,}: {pr + co} n ({pr} prime), {t['rows']} (n, b)")
        print(f"  (160) R λ = σ 2^((n−1)/4) at {t['r']} of {t['rows']}; controls λ̄ {t['r_conj']}, σ = 1 {t['r_one']}")
        print(f"  (161) R₁ λ = χ₈(x) ζ₈^(−xy) 2^m ε^(−⌈(n−1)/4⌉) at {t['r1']} of {t['rows']}; controls λ̄ "
              f"{t['r1_conj']}, no χ₈(x) {t['r1_chi']}, ζ₈^(xy) {t['r1_zeta']}, ⌊(n−1)/4⌋ {t['r1_floor']}")
        print(f"  (162) R₃ λ = s ζ₁₆^(xy) 2^(5(n−1)/8) ε^(−⌈(n−1)/4⌉/2) at {t['r3']} of {t['rows']}; controls λ̄ "
              f"{t['r3_conj']}, ζ₁₆^(−xy) {t['r3_zeta']}, s = 1 {t['r3_one']}, ⌊(n−1)/4⌋ {t['r3_floor']}")
    rows, good, ctl = octic(pari, 20000)
    print(f"(162) at p ≡ 1 mod 8 below 20,000: (8/ε)^((p−1)/8) ≡ ζ₈^(−xy/2) mod 𝔓 at {good} of {rows} (p, λ, 𝔓); "
          f"control ζ₈^(xy/2) {ctl}")


if __name__ == "__main__":
    main()
