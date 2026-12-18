"""Checks of the steps in the proof of the phase of law (158) at n ≡ 3 mod 8, proofs/sqrt-2.md.

At squarefree n ≡ 3 mod 8 and b ≡ 0 mod 4, with χ = (·/n), e = Im ν, f = −xy, m = (b² + 2)/n², M of law (158),
F(z) = Σ χ(k) e(k²z/4 + k/4) and G(z) = Σ e(k²z/4 + k/4) = θ₀(z + 1/2):

  (a) F(Mz)/G(Mz) = iχ(2f) n^(−1/2) F(z)/G(n²z) at two points z off τ
  (b) e ≡ 3 mod 4, m ≡ 2 mod 4, and 16f | ℓ²(e − ē b'²) − 4fℓ(ē b' + 1) at every ℓ mod 16f, with ē e ≡ 1 mod 64f and
      b' n ≡ 1 mod 8f: the part mod 8f of the Poisson step is C₀ e(ℓ/4)
  (c) the part mod 8f itself, Σ_(r mod 8f) e(r²e/(16f) + r/4 + ℓb'r/(8f)) e(ℓ²e/(16f)) = C₀ e(ℓ/4), summed exactly
  (d) Θ_n(w) = −i F(τ) and G(τ) = θ₀(τ + 1/2) = χ₋₈(x) λ θ₄(√−2), (157) at odd b
  (e) Θ_n(w)² = −iχ₋₄(y) λ |Θ_n(w)|²/√n

Controls: −iχ(2f) in (a), b odd in (b) and (c), and no i in (e).

usage: uv run --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase158n3.py [--max 200]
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


def setup(n, b, x, y):
    m = (b * b + 2) // (n * n)
    l2 = (x * x - 2 * y * y, 2 * x * y)
    e = (b * l2[1] + l2[0]) // (n * n)
    return m, e, -x * y


def twoadic(n, e, f):
    """(b) the congruence at every ℓ, and (c) the exact sum mod 8f against C₀ e(ℓ/4)"""
    F = abs(f)
    eb = pow(e, -1, 64 * F)
    bp = pow(n, -1, 8 * F)
    cong = all((j * j * (e - eb * bp * bp) - 4 * f * j * (eb * bp + 1)) % (16 * F) == 0 for j in range(16 * F))

    def part(j):
        return mp.fsum(mp.expjpi(2 * mp.mpf(r * r * e + 4 * f * r + 2 * j * bp * r + j * j * e) / (16 * f))
                       for r in range(8 * F))

    c0 = part(0)
    exact = all(abs(part(j) - c0 * mp.expjpi(mp.mpf(j) / 2)) < 1e-25 for j in range(16 * F))
    return cong, exact


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=200)
    args = ap.parse_args()
    th4 = mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(2)))
    c = dict(rows=0, primes=0, zero=0, a=0, a_ctl=0, b=0, b_ctl=0, c=0, c_ctl=0, d=0, e=0, e_ctl=0)
    for composite in (False, True):
        for n, fs in moduli(args.max, composite):
            if n % 8 != 3:
                continue
            for b0 in roots(n):
                b = lift(b0, n, 8, 0)
                x, y = lam(n, b0)
                m, e, f = setup(n, b, x, y)
                A, B, C = n * n * e, -e * b - f * m, 4 * n * n * f
                tau = mp.mpc(b, mp.sqrt(2)) / (2 * n * n)
                K = int(mp.sqrt(40 * 2.31 * 4 / (2 * mp.pi * tau.imag * 0.5))) + 5

                def F(z):
                    return mp.fsum(jacobi(k, n) * mp.expjpi(2 * (k * k * z / 4 + mp.mpf(k) / 4))
                                   for k in range(-K, K + 1))

                def G(z):
                    return mp.fsum(mp.expjpi(2 * (k * k * z / 4 + mp.mpf(k) / 4)) for k in range(-K, K + 1))

                def Mz(z):
                    return (A * z + B) / (C * z + A)

                c["rows"] += 1
                c["primes"] += not composite
                kap = 1j * jacobi(2 * f, n) / mp.sqrt(n)
                good = ctl = True
                for dz in (mp.mpc(0, 0.3), mp.mpc(0.4, 0.2)):
                    z = tau + dz * tau.imag
                    w = Mz(z)
                    r = F(w) / G(w) / (F(z) / G(n * n * z))
                    good &= abs(r - kap) < 1e-20
                    ctl &= abs(r + kap) < 1e-20
                c["a"] += good
                c["a_ctl"] += ctl
                cong, exact = twoadic(n, e, f)
                c["b"] += e % 4 == 3 and m % 4 == 2 and cong
                c["c"] += exact
                bo = lift(b0, n, 2, 1)
                mo, eo, fo = setup(n, bo, x, y)
                cong_o, exact_o = twoadic(n, eo, fo)
                c["b_ctl"] += cong_o
                c["c_ctl"] += exact_o
                L = mp.mpc(x, y * mp.sqrt(2))
                w8 = mp.mpc(b, mp.sqrt(2)) / (n * n) / 8
                Th = mp.fsum(jacobi(n, abs(k)) * mp.expjpi(2 * k * k * w8) for k in range(-K, K + 1) if k % 2)
                c["d"] += abs(Th + 1j * F(tau)) < 1e-25 and abs(G(tau) - chi8m(x) * L * th4) < 1e-25
                if abs(Th) < 1e-25:
                    c["zero"] += 1
                    continue
                rhs = L * abs(Th) ** 2 / mp.sqrt(n)
                c["e"] += abs(Th * Th + 1j * chi4(y) * rhs) < 1e-20 * abs(rhs)
                c["e_ctl"] += abs(Th * Th + chi4(y) * rhs) < 1e-20 * abs(rhs)
    print(f"squarefree n ≡ 3 mod 8 below {args.max:,}, b ≡ 0 mod 8: {c['rows']} (n, b), {c['primes']} at primes")
    print(f"(a) F(Mz)/G(Mz) = iχ(2f) n^(−1/2) F(z)/G(n²z) at two points: {c['a']} (control −iχ(2f): {c['a_ctl']})")
    print(f"(b) e ≡ 3, m ≡ 2 mod 4, and the congruence mod 16f at every ℓ: {c['b']} (control, b odd: {c['b_ctl']})")
    print(f"(c) the part mod 8f is C₀ e(ℓ/4) at every ℓ, summed exactly: {c['c']} (control, b odd: {c['c_ctl']})")
    print(f"(d) Θ_n(w) = −iF(τ) and G(τ) = χ₋₈(x) λ θ₄(√−2): {c['d']}")
    print(f"(e) Θ_n(w)² = −iχ₋₄(y) λ |Θ_n(w)|²/√n: {c['e']} of the {c['rows'] - c['zero']} with Θ_n(w) ≠ 0 "
          f"(control, no i: {c['e_ctl']}); Θ_n(w) = 0 at {c['zero']}")


if __name__ == "__main__":
    main()
