"""
The squared line of (56) at d = 2, where X_j/√2 is the integer: 2 X_j² ≡ 64^j a_p^(2j) (−2)^(−k/2) (δ^j G_k)² mod p.

The L-values, δ^j G_k mod p and the generator come from laws/heegner3.py. The control is the line as cm.md
states it, with X_j² for 2 X_j².

usage: uv run --with numpy --with sympy python proofs/congruences/xsq.py [--max 1500] [--j 2]
"""
import argparse
import math
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))
import heegner3 as h                                                    # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1500)
    ap.add_argument("--j", type=int, default=2)
    args = ap.parse_args()
    J, d = args.j, 2
    h.init(J)
    _, c4, c6 = h.FIELDS[d]
    out = Counter()
    for p in h.primes(d, args.max):
        k = (p + 1) // 2
        a = h.ap(d, p)
        r = (-h.roots(d, p)[0]) % p
        L, err = h.lvals(d, p, r, J)
        E2 = h.eta2(d)
        jt, g4, g6 = h.jet(p, k, J, c4, c6)
        rr = h.KAPPA[d]
        s = rr.numerator * g6 * pow(rr.denominator * g4, -1, p) % p
        for j in range(1, J + 1):
            Pj = h.deriv(p, jt, g4, g6, s, h.EXPR[j])
            X = math.factorial(j) * p ** ((2 * j + 1) / 4) * abs(L[j]) / (math.pi ** (j + 1) * E2 ** (2 * j + 1))
            Xn = X / math.sqrt(2)
            if X * (err[j] / max(abs(L[j]), 1e-300) + 1e-15) > 0.05 or abs(Xn - round(Xn)) > 0.05:
                continue
            Xi = round(Xn)
            rhs = pow(64 * a * a, j, p) * Pj * Pj % p
            unit = pow(-d, k // 2, p)                                      # (−2)^(k/2)
            out["n", j] += 1
            out["line", j] += 4 * Xi * Xi * unit % p == rhs              # 2 X_j² = 4 (X_j/√2)²
            out["as stated", j] += 2 * Xi * Xi * unit % p == rhs         # X_j² = 2 (X_j/√2)²
            out["zero", j] += Xi % p == 0
    for j in range(1, J + 1):
        print(f"j = {j}: 2 X_j² line at {out['line', j]} of {out['n', j]} primes p ≡ 3 mod 8 below {args.max};"
              f" control, X_j² as stated: {out['as stated', j]}; p | X_j at {out['zero', j]}")


if __name__ == "__main__":
    main()
