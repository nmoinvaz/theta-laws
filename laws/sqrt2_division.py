"""Laws 160–161: products of the λ-division values of y² = x³ + 4x² + 2x over Q(√−2).

E is y² = x³ + 4x² + 2x, of conductor 256 with CM by Z[√−2], and its 2-torsion is (0, 0) and (e₁, 0), (e₂, 0) with
e₁ = −2 + √2, e₂ = −2 − √2. Let n be odd and squarefree with every prime p | n split in K = Q(√−2), b² ≡ −2 mod n², and
λ = x + y√−2 the divisor of b − √−2 of norm n with x ≡ 1 or 3 mod 8, as in laws/sqrt2.py. E[λ] is cyclic of order n.
Let m = (n − 1)/2 and let the products run over the m classes of (E[λ] ∖ 0)/±, on which x is defined.

    (160) R = Π x(P):          R λ = σ 2^((n−1)/4), with σ of law (158): (−1)^((n−1)/8) at n ≡ 1 mod 8 and −iχ₋₄(y)
          at n ≡ 3 mod 8. So R λ = ±(√−2)^m, with sign (−1)^((n−1)/8) at n ≡ 1 mod 8 and (b/n) = −χ₋₄(y) at n ≡ 3 mod 8.
    (161) R₁ = Π (x(P) − e₁):  R₁ λ = χ₈(x) ζ₈^(−xy) 2^m ε^(−⌈(n−1)/4⌉),  ε = 1 + √2,  ζ₈ = e^(iπ/4)

R₂ = Π (x(P) − e₂) is the conjugate of R₁ under √2 → −√2, which fixes √−2.

Controls: λ̄ for λ in both; σ = 1 in (160); in (161), no χ₈(x), ζ₈^(xy) for ζ₈^(−xy), and ⌊(n−1)/4⌋ for ⌈(n−1)/4⌉.

usage: uv run --with numpy --with cypari2 python laws/sqrt2_division.py [--max 1500]
"""

import argparse
import cypari2

from sqrt2 import chi4, lam, moduli, roots


def chi8(m):
    return 1 if m % 8 in (1, 7) else -1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1500)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9, silent=True)
    pari.set_real_precision(60)
    pari("E = ellinit([0, 4, 0, 2, 0]); w2 = E.omega[2]; e1 = -2 + sqrt(2); z8 = exp(I*Pi/4); eps = 1 + sqrt(2)")

    def ok(lhs, rhs):
        """lhs = rhs to 40 digits"""
        return bool(pari(f"r = {rhs}; abs({lhs} - r) < 1e-40 * abs(r)"))

    # the period lattice is w2 Z[√−2]
    lat = pari("E.omega[1] / w2 - sqrt(-2)")
    keys = ["rows", "r", "r_conj", "r_one", "r1", "r1_conj", "r1_chi", "r1_zeta", "r1_floor"]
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
                pari("R = prod(k = 1, #X, X[k]); R1 = prod(k = 1, #X, X[k] - e1)")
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
    print(f"# E = y² = x³ + 4x² + 2x; period lattice ω₂ Z[√−2] to {abs(complex(lat)):.0e}")
    for cls in (1, 3):
        t = tot[cls]
        pr, co = nums[cls]
        print(f"n ≡ {cls} mod 8 below {args.max:,}: {pr + co} n ({pr} prime), {t['rows']} (n, b)")
        print(f"  (160) R λ = σ 2^((n−1)/4) at {t['r']} of {t['rows']}; controls λ̄ {t['r_conj']}, σ = 1 {t['r_one']}")
        print(f"  (161) R₁ λ = χ₈(x) ζ₈^(−xy) 2^m ε^(−⌈(n−1)/4⌉) at {t['r1']} of {t['rows']}; controls λ̄ "
              f"{t['r1_conj']}, no χ₈(x) {t['r1_chi']}, ζ₈^(xy) {t['r1_zeta']}, ⌊(n−1)/4⌋ {t['r1_floor']}")


if __name__ == "__main__":
    main()
