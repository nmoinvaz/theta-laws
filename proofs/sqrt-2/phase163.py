"""Checks of the steps in the proof of the phase of law (163), proofs/sqrt-2.md.

At squarefree n ≡ 1 mod 8 and b ≡ 0 mod 8, with χ = (·/n), e = Im ν, f = −xy (even), m = (b² + 2)/n², M of law (158),
F₁(z) = Σ k χ(k) e(k²z/4 + k/4), G(z) = Σ e(k²z/4 + k/4) = θ₀(z + 1/2) and j(z) = G(Mz)/G(n²z):

  (a) F₁(Mz)/F₁(z) = χ(2f) n^(−3/2) j(z)³ and j(z)² = Cz + A, at two points z off τ
  (b) e ≡ 1 and m ≡ 2 mod 4; with ē e ≡ 1 mod 64f and b' n ≡ 1 mod 8f, 16f | e − ē b'² and 4 | ē b' − 1
  (c) S₈(ℓ) = Σ_(r mod 8f) e((r²e + 4fr + 2ℓb'r + ℓ²e)/(16f)) is S₈(0) e(−ℓ/4) at every ℓ mod 16f, and S₈(0)² = 8if,
      summed exactly
  (d) F₁(τ) = i T'(w) and G(τ) = ζ λ θ₄(√−2) with ζ = χ₋₈(x) (−1)^(y/2), (157) at the odd b + n²
  (e) χ(2f) ζ = (−1)^((n−1)/8), and T'(w)² = (−1)^((n−1)/8) λ³ |T'(w)|²/n^(3/2)

Controls: −χ(2f) in (a), −(Cz + A) for j², e(+ℓ/4) in (c), and σ = 1 in (e).

usage: uv run --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase163.py [--max 200]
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


def twoadic(n, e, f):
    """(b) the congruences, and (c) S₈(ℓ) against S₈(0) e(∓ℓ/4) and S₈(0)² against 8if"""
    F = abs(f)
    eb = pow(e, -1, 64 * F)
    bp = pow(n, -1, 8 * F)
    cong = (e - eb * bp * bp) % (16 * F) == 0 and (eb * bp - 1) % 4 == 0

    def part(j):
        return mp.fsum(mp.expjpi(2 * mp.mpf(r * r * e + 4 * f * r + 2 * j * bp * r + j * j * e) / (16 * f))
                       for r in range(8 * F))

    c0 = part(0)
    minus = plus = True
    for j in range(16 * F):
        s = part(j)
        minus &= abs(s - c0 * mp.expjpi(-mp.mpf(j) / 2)) < 1e-25
        plus &= abs(s - c0 * mp.expjpi(mp.mpf(j) / 2)) < 1e-25
    return cong, minus, plus, abs(c0 * c0 - 8j * f) < 1e-25


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=200)
    args = ap.parse_args()
    th4 = mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(2)))
    c = dict(rows=0, primes=0, zero=0, a=0, a_ctl=0, j=0, j_ctl=0, b=0, c=0, c_ctl=0, g=0, d=0, e=0, e_ctl=0, sig=0)
    for composite in (False, True):
        for n, fs in moduli(args.max, composite):
            if n % 8 != 1:
                continue
            for b0 in roots(n):
                b = lift(b0, n, 8, 0)
                x, y = lam(n, b0)
                m = (b * b + 2) // (n * n)
                e = (b * 2 * x * y + x * x - 2 * y * y) // (n * n)
                f = -x * y
                A, B, C = n * n * e, -e * b - f * m, 4 * n * n * f
                tau = mp.mpc(b, mp.sqrt(2)) / (2 * n * n)
                K = int(mp.sqrt(40 * 2.31 * 4 / (2 * mp.pi * tau.imag * 0.5))) + 5

                def F1(z):
                    return mp.fsum(k * jacobi(k, n) * mp.expjpi(2 * (k * k * z / 4 + mp.mpf(k) / 4))
                                   for k in range(-K, K + 1))

                def G(z):
                    return mp.fsum(mp.expjpi(2 * (k * k * z / 4 + mp.mpf(k) / 4)) for k in range(-K, K + 1))

                c["rows"] += 1
                c["primes"] += not composite
                kap = jacobi(2 * f, n) / mp.mpf(n) ** 1.5
                good = ctl = jgood = jctl = True
                for dz in (mp.mpc(0, 0.3), mp.mpc(0.4, 0.2)):
                    z = tau + dz * tau.imag
                    w = (A * z + B) / (C * z + A)
                    jz = G(w) / G(n * n * z)
                    r = F1(w) / F1(z)
                    good &= abs(r - kap * jz ** 3) < 1e-20 * abs(r)
                    ctl &= abs(r + kap * jz ** 3) < 1e-20 * abs(r)
                    jgood &= abs(jz * jz - (C * z + A)) < 1e-20 * abs(C * z + A)
                    jctl &= abs(jz * jz + (C * z + A)) < 1e-20 * abs(C * z + A)
                c["a"] += good
                c["a_ctl"] += ctl
                c["j"] += jgood
                c["j_ctl"] += jctl
                cong, minus, plus, g0 = twoadic(n, e, f)
                c["b"] += e % 4 == 1 and m % 4 == 2 and f % 2 == 0 and cong
                c["c"] += minus
                c["c_ctl"] += plus
                c["g"] += g0
                L = mp.mpc(x, y * mp.sqrt(2))
                w8 = mp.mpc(b, mp.sqrt(2)) / (n * n) / 8
                Tp = mp.fsum(k * chi4(k) * jacobi(n, abs(k)) * mp.expjpi(2 * k * k * w8)
                             for k in range(-K, K + 1) if k % 2)
                zeta = chi8m(x) * (-1) ** (y // 2)
                c["d"] += abs(F1(tau) - 1j * Tp) < 1e-25 * abs(F1(tau)) + 1e-30 and \
                    abs(G(tau) - zeta * L * th4) < 1e-25
                sig = (-1) ** ((n - 1) // 8)
                c["sig"] += jacobi(2 * f, n) * zeta == sig
                if abs(Tp) < 1e-20:
                    c["zero"] += 1
                    continue
                rhs = L ** 3 * abs(Tp) ** 2 / mp.mpf(n) ** 1.5
                c["e"] += abs(Tp * Tp - sig * rhs) < 1e-20 * abs(rhs)
                c["e_ctl"] += abs(Tp * Tp - rhs) < 1e-20 * abs(rhs)
    nz = c["rows"] - c["zero"]
    print(f"squarefree n ≡ 1 mod 8 below {args.max:,}, b ≡ 0 mod 8: {c['rows']} (n, b), {c['primes']} at primes")
    print(f"(a) F₁(Mz)/F₁(z) = χ(2f) n^(−3/2) j³ at two points: {c['a']} (control −χ(2f): {c['a_ctl']}); "
          f"j² = Cz + A: {c['j']} (control −(Cz + A): {c['j_ctl']})")
    print(f"(b) e ≡ 1, m ≡ 2 mod 4, f even, 16f | e − ē b'² and 4 | ē b' − 1: {c['b']}")
    print(f"(c) S₈(ℓ) = S₈(0) e(−ℓ/4) at every ℓ: {c['c']} (control e(+ℓ/4): {c['c_ctl']}); S₈(0)² = 8if: {c['g']}")
    print(f"(d) F₁(τ) = i T'(w) and G(τ) = χ₋₈(x) (−1)^(y/2) λ θ₄(√−2): {c['d']}")
    print(f"(e) χ(2f) ζ = (−1)^((n−1)/8): {c['sig']}; T'² = (−1)^((n−1)/8) λ³ |T'|²/n^(3/2): {c['e']} of the {nz} "
          f"with T' ≠ 0 (control σ = 1: {c['e_ctl']}); T' = 0 at {c['zero']}")


if __name__ == "__main__":
    main()
