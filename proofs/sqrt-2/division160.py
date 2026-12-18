"""Checks of the steps in the proofs of law (160), the fourth power in (161) and the square of (162), proofs/sqrt-2.md.

E is y² = x³ + 4x² + 2x = f(x), with 2-torsion T = (0, 0), T₁ = (e₁, 0), T₂ = (e₂, 0), e₁ = −2 + √2. H is a half of
E[λ] ∖ 0, B(X) = Π_H (X − x(P)), R = B(0) (−1)^m and R₁ = B(e₁) (−1)^m.

  (a) at T and at T₁: x(λQ) − x(λT_i) = λ⁻² (x(Q) − x(T_i)) Π_H (x(Q) − x(T_i + P))² / B(x(Q))², with λT = T, and
      λT₁ = T₁ at y even, T₂ at y odd; and x(T_i + P) = e_i + f'(e_i)/(x(P) − e_i)
  (b) (R λ)⁴ = 2^(2m) and (R₁ λ)⁴ = f'(e₁)^(2m), or f'(e₁)^(2m+1)/f'(e₂) at y odd
  (c) at prime n: R λ ≡ (−1)^m ε(λ) mod λ, with ε(λ) of Hashimoto–Long–Yang, Lemma 3
  (d) R λ = σ (√−2)^m with σ = χ₋₄(n) ε(λ) (−xy/n), for both generators ±λ
  (e) a_p = 2 ε(λ) x at primes p ≡ 1, 3 mod 8, the normalization of the character
  (f) at primes p ≡ 1 mod 8, R₁ ≡ R modulo every prime above λ, so (160) and (161) give
      χ₈(x) ζ₈^(−xy) 2^m ε^(−m/2) ≡ σ_p b^m mod p, ε = 1 + √2, for both residues of i, with √−2 ≡ b
  (g) x(√−2 Q) − e₁ = −(x(Q) + √2)²/(2x(Q)) at a point Q off the torsion, and R₃² = (−2)^m R R₁ with
      R₃ = Π_H (x(P) + √2) = (−1)^m B(−√2)

Controls: λ̄ for λ in (a), no (−1)^m in (c), no χ₋₄(n) in (d), a_p = 2x in (e), ζ₈^(xy) in (f), 2^m for (−2)^m and
R₂ for R₁ in (g).

usage: uv run --with numpy --with cypari2 python proofs/sqrt-2/division160.py [--max 400] [--max-p 20000]
"""

import argparse
import pathlib
import sys

import cypari2

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "laws"))
from common import isprime, jacobi  # noqa: E402
from sqrt2 import lam, moduli, roots  # noqa: E402


def chi4(m):
    return 1 if m % 4 == 1 else -1


def chi8m(m):
    return 1 if m % 8 in (1, 3) else -1


def eps(x, y):
    """ψ(λ)/λ: χ₋₈(x) (−1)^(y/2) at y even, −χ₋₈(x) at y odd"""
    return chi8m(x) * ((1 if y % 4 == 0 else -1) if y % 2 == 0 else -1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=400)
    ap.add_argument("--max-p", type=int, default=20000)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9, silent=True)
    pari.set_real_precision(60)
    pari("E = ellinit([0, 4, 0, 2, 0]); w2 = E.omega[2]; e1 = -2 + sqrt(2); e2 = -2 - sqrt(2); "
         "zT = ellpointtoz(E, [0, 0]); zT1 = ellpointtoz(E, [e1, 0])")
    # a GP definition takes the rest of its line as its body
    pari("df(t) = 3*t^2 + 8*t + 2")
    pari("B(t) = prod(k = 1, #X, t - X[k])")

    def ok(lhs, rhs, tol=1e-35):
        return bool(pari(f"r = {rhs}; abs({lhs} - r) < {tol} * max(1, abs(r))"))

    c = dict(a=0, a_ctl=0, trans=0, b=0, b1=0, c=0, c_ctl=0, c_n=0, e=0, e_ctl=0, rows=0, e_n=0, g=0, g_two=0, g_r2=0)
    pari("zq = 0.1234 + 0.0567*I; xq = ellztopoint(E, zq)[1]")
    iso = ok("ellztopoint(E, sqrt(-2)*zq)[1] - e1", "-(xq + sqrt(2))^2/(2*xq)")
    for composite in (False, True):
        for n, fs in moduli(args.max, composite):
            for b in roots(n):
                x, y = lam(n, b)
                m = (n - 1) // 2
                c["rows"] += 1
                pari(f"lc = ({x}) + ({y})*sqrt(-2); lb = conj(lc); Z = vector({m}, k, k*w2/lc); "
                     f"X = vector(#Z, k, ellztopoint(E, Z[k])[1]); R = B(0) * (-1)^{m}; R1 = B(e1) * (-1)^{m}")
                # (a) at a point Q off the torsion, for T and T₁
                good = ctl = True
                for zt, et, image in (("zT", "0", "0"), ("zT1", "e1", "e1" if y % 2 == 0 else "e2")):
                    pari(f"XT = vector(#Z, k, ellztopoint(E, Z[k] + {zt})[1]); zq = 0.1234 + 0.0567*I; "
                         f"xq = ellztopoint(E, zq)[1]; rhs = (xq - {et}) * prod(k = 1, #XT, xq - XT[k])^2 / B(xq)^2")
                    good &= ok(f"ellztopoint(E, lc*zq)[1] - {image}", "rhs / lc^2", 1e-30)
                    ctl &= ok(f"ellztopoint(E, lb*zq)[1] - {image}", "rhs / lb^2", 1e-30)
                    c["trans"] += all(ok(f"XT[{k}]", f"{et} + df({et})/(X[{k}] - {et})")
                                      for k in range(1, min(m, 6) + 1))
                c["a"] += good
                c["a_ctl"] += ctl
                # (b)
                c["b"] += ok("(R*lc)^4", f"2^{2 * m}")
                c["b1"] += ok("(R1*lc)^4", f"df(e1)^{2 * m}" if y % 2 == 0 else f"df(e1)^{2 * m + 1}/df(e2)")
                # Rλ = u + v√−2 exactly
                u = int(pari("round(real(R*lc))"))
                v = int(pari("round(imag(R*lc)/sqrt(2))"))
                assert ok("R*lc", f"{u} + {v}*sqrt(-2)")
                # (c) at prime n, b ≡ √−2 mod λ
                if not composite:
                    c["c_n"] += 1
                    res = (u + v * b) % n
                    c["c"] += res == ((-1) ** m * eps(x, y)) % n
                    c["c_ctl"] += res == eps(x, y) % n
                # (d) for λ and −λ, with R the same
                for s in (1, -1):
                    c["e_n"] += 1
                    sig = chi4(n) * eps(s * x, s * y) * jacobi(-(s * x) * (s * y), n)
                    c["e"] += ok(f"R*({s})*lc", f"{sig}*sqrt(-2)^{m}")
                    c["e_ctl"] += ok(f"R*({s})*lc", f"{sig * chi4(n)}*sqrt(-2)^{m}")
                # (g) the square of (162)
                pari(f"R3 = B(-sqrt(2)) * (-1)^{m}; R2 = B(e2) * (-1)^{m}")
                c["g"] += ok("R3^2", f"(-2)^{m} * R * R1")
                c["g_two"] += ok("R3^2", f"2^{m} * R * R1")
                c["g_r2"] += ok("R3^2", f"(-2)^{m} * R * R2")
    print(f"(n, b) with n below {args.max:,}, prime and composite: {c['rows']}")
    print(f"(a) x∘λ factors at T and T₁: {c['a']} of {c['rows']} (control λ̄: {c['a_ctl']}); "
          f"x(T_i + P) = e_i + f'(e_i)/(x(P) − e_i): {c['trans']} of {2 * c['rows']} rows")
    print(f"(b) (R λ)⁴ = 2^(2m): {c['b']}; (R₁ λ)⁴ = f'(e₁)^(2m) or f'(e₁)^(2m+1)/f'(e₂): {c['b1']}")
    print(f"(c) prime n, R λ ≡ (−1)^m ε(λ) mod λ: {c['c']} of {c['c_n']} (control, no (−1)^m: {c['c_ctl']})")
    print(f"(d) R λ = χ₋₄(n) ε(λ) (−xy/n) (√−2)^m, λ and −λ: {c['e']} of {c['e_n']} "
          f"(control, no χ₋₄(n): {c['e_ctl']})")
    good = ctl = tot = 0
    for p in range(3, args.max_p, 2):
        if p % 8 not in (1, 3) or not isprime(p):
            continue
        b = next(t for t in range(p) if (t * t + 2) % p == 0)
        x, y = lam(p, b)
        a = int(pari(f"ellap(E, {p})"))
        tot += 1
        good += a == 2 * eps(x, y) * x
        ctl += a == 2 * x
    print(f"(e) a_p = 2 ε(λ) x at primes p ≡ 1, 3 mod 8 below {args.max_p:,}: {good} of {tot} (control 2x: {ctl})")
    good = ctl = tot = 0
    for p in range(17, args.max_p, 8):
        if not isprime(p):
            continue
        b = next(t for t in range(p) if (t * t + 2) % p == 0)
        x, y = lam(p, b)
        m = (p - 1) // 2
        chi8 = 1 if x % 8 in (1, 7) else -1
        rhs = (-1) ** ((p - 1) // 8) * pow(b, m, p) % p
        for io in (t for t in range(p) if (t * t + 1) % p == 0):
            s2 = b * pow(io, -1, p) % p
            z8 = (1 + io) * pow(s2, -1, p) % p
            unit = pow(2, m, p) * pow(1 + s2, -(m // 2), p) % p
            tot += 1
            good += chi8 * pow(z8, (-x * y) % 8, p) * unit % p == rhs
            ctl += chi8 * pow(z8, (x * y) % 8, p) * unit % p == rhs
    print(f"(f) the quartic character of 1 + √2 at primes p ≡ 1 mod 8 below {args.max_p:,}, both residues of i: "
          f"{good} of {tot} (control ζ₈^(xy): {ctl})")
    print(f"(g) x(√−2 Q) − e₁ = −(x(Q) + √2)²/(2x(Q)): {iso}; R₃² = (−2)^m R R₁: {c['g']} of {c['rows']} "
          f"(controls 2^m: {c['g_two']}, R₂: {c['g_r2']})")


if __name__ == "__main__":
    main()
