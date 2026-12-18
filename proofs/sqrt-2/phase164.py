"""Checks of the steps in the proof of the phase of law (164), proofs/sqrt-2.md.

With M = (A, B; C, A) of law (158), g = M/n in SL₂(R), χ = (·/n) and ∂ = (1/2πi) d/dz − 1/(8π Im z), the Maass
derivative of weight 1/2:

  (a) at n ≡ 1 mod 8, b odd, θ(z) = Σ χ(k) e(k²z) and j = θ₀(Mz)/θ₀(n²z): θ(Mz) = χ(2f) n^(−1/2) j θ(z),
      (∂θ)(Mz) = χ(2f) n^(−5/2) j⁵ (∂θ)(z) and j² = Cz + A, at two points z off τ
  (b) at n ≡ 3 mod 8, b ≡ 0 mod 8, F(z) = Σ χ(k) i^k e(k²z/4) and j = G(Mz)/G(n²z) with G(z) = θ₀(z + 1/2):
      F(Mz) = iχ(2f) n^(−1/2) j F(z), (∂F)(Mz) = iχ(2f) n^(−5/2) j⁵ (∂F)(z) and j² = Cz + A, at two points z off τ
  (c) j(τ) = (−1)^(y/2) λ̄ in (a) and χ₋₈(x) λ̄ in (b)
  (d) (∂ϑ)² = σ λ⁵ |∂ϑ|²/n^(5/2) with ϑ and σ of (158), ∂ϑ = (∂θ)(τ)/2 at n ≡ 1 and (∂F)(τ)/(2i) at n ≡ 3

Controls: j³ and j for j⁵ in (a) and (b), −j² for Cz + A, and σ = 1 in (d).

usage: uv run --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase164.py [--max 200]
"""

import argparse
import pathlib
import sys

import mpmath as mp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "laws"))
from common import jacobi  # noqa: E402
from sqrt2 import lam, lift, moduli, roots  # noqa: E402

mp.mp.dps = 40


def chi4(m):
    return 1 if m % 4 == 1 else -1


def chi8m(m):
    return 1 if m % 8 in (1, 3) else -1


def series(coef, den, K):
    """f(z) = Σ a(k) e(k²z/den) and ∂f(z), the Maass derivative of weight 1/2"""
    ks = [k for k in range(-K, K + 1) if coef(k)]
    cs = {k: coef(k) for k in ks}

    def f(z):
        return mp.fsum(cs[k] * mp.expjpi(2 * k * k * z / den) for k in ks)

    def d(z):
        t = 1 / (8 * mp.pi * z.imag)
        return mp.fsum(cs[k] * (mp.mpf(k * k) / den - t) * mp.expjpi(2 * k * k * z / den) for k in ks)
    return f, d


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=200)
    args = ap.parse_args()
    keys = ("rows", "primes", "base", "d5", "d3", "d1", "jj", "jj_ctl", "jt", "ph", "ph_ctl", "zero")
    out = {cls: dict.fromkeys(keys, 0) for cls in (1, 3)}
    for composite in (False, True):
        for n, fs in moduli(args.max, composite):
            cls = n % 8
            for b0 in roots(n):
                c = out[cls]
                x, y = lam(n, b0)
                b = lift(b0, n, 2, 1) if cls == 1 else lift(b0, n, 8, 0)
                m = (b * b + 2) // (n * n)
                e = (b * 2 * x * y + x * x - 2 * y * y) // (n * n)
                f = -x * y
                A, B, C = n * n * e, -e * b - f * m, 4 * n * n * f
                tau = mp.mpc(b, mp.sqrt(2)) / (2 * n * n)
                K = int(mp.sqrt(40 * 2.31 * 4 / (2 * mp.pi * tau.imag * 0.5))) + 5
                if cls == 1:
                    F, dF = series(lambda k: jacobi(k % n, n), 1, K)
                    G, _ = series(lambda k: 1, 1, K)
                    kap = jacobi(2 * f, n)
                    zeta = (-1) ** (y // 2)
                else:
                    F, dF = series(lambda k: jacobi(k % n, n) * (1j) ** (k % 4), 4, K)
                    G, _ = series(lambda k: (1j) ** (k % 4), 4, K)
                    kap = 1j * jacobi(2 * f, n)
                    zeta = chi8m(x)
                c["rows"] += 1
                c["primes"] += not composite
                ok = dict(base=True, d5=True, d3=True, d1=True, jj=True, jj_ctl=True)
                for dz in (mp.mpc(0, 0.3), mp.mpc(0.4, 0.2)):
                    z = tau + dz * tau.imag
                    w = (A * z + B) / (C * z + A)
                    j = G(w) / G(n * n * z)
                    lhs, rhs = dF(w), dF(z)
                    ok["base"] &= abs(F(w) - kap * j * F(z) / mp.sqrt(n)) < 1e-20 * abs(F(w))
                    for p, key in ((5, "d5"), (3, "d3"), (1, "d1")):
                        ok[key] &= abs(lhs - kap * j ** p * rhs / mp.mpf(n) ** 2.5) < 1e-20 * abs(lhs)
                    ok["jj"] &= abs(j * j - (C * z + A)) < 1e-20 * abs(C * z + A)
                    ok["jj_ctl"] &= abs(j * j + (C * z + A)) < 1e-20 * abs(C * z + A)
                for key, v in ok.items():
                    c[key] += v
                lb = mp.mpc(x, -y * mp.sqrt(2))
                jt = G(-mp.conj(tau)) / G(n * n * tau)
                c["jt"] += abs(jt - zeta * lb) < 1e-25 * abs(lb)
                D = dF(tau) / 2 if cls == 1 else dF(tau) / 2j
                if abs(D) < 1e-20:
                    c["zero"] += 1
                    continue
                sig = (-1) ** ((n - 1) // 8) if cls == 1 else -1j * chi4(y)
                lm = mp.conj(lb)
                rhs = lm ** 5 * abs(D) ** 2 / mp.mpf(n) ** 2.5
                c["ph"] += abs(D * D - sig * rhs) < 1e-20 * abs(rhs)
                c["ph_ctl"] += abs(D * D - rhs) < 1e-20 * abs(rhs)
    for cls, c in out.items():
        print(f"n ≡ {cls} mod 8 below {args.max:,}: {c['rows']} (n, b), {c['primes']} at primes")
        name = "(a) θ" if cls == 1 else "(b) F"
        print(f"{name}(Mz) = κ n^(−1/2) j {name[4]}(z): {c['base']}; (∂{name[4]})(Mz) = κ n^(−5/2) j⁵ (∂{name[4]})(z): "
              f"{c['d5']} (controls j³: {c['d3']}, j: {c['d1']}); j² = Cz + A: {c['jj']} (control −(Cz + A): "
              f"{c['jj_ctl']})")
        print(f"(c) j(τ) = ζ λ̄: {c['jt']}")
        print(f"(d) (∂ϑ)² = σ λ⁵ |∂ϑ|²/n^(5/2): {c['ph']} of the {c['rows'] - c['zero']} with ∂ϑ ≠ 0 (control σ = 1: "
              f"{c['ph_ctl']})")


if __name__ == "__main__":
    main()
