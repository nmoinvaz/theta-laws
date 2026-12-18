"""Checks of the steps in the proof of the phase of law (159), proofs/sqrt-2.md.

At squarefree n ≡ 3 mod 8 and b odd, with T(z) = Σ k (k/n) e^(2πik²z), χ = (·/n), e = Im ν, f = −xy and M of law (158):

  (a) T(Mz)/T(z) = −iχ(2f) n^(−3/2) (θ₀(Mz)/θ₀(n²z))³ at two points z off τ
  (b) e ≡ 1 mod 4, and M has determinant n² and maps τ to −τ̄
  (c) χ(2f) = χ₋₈(x) χ₋₄(y)
  (d) θ₀(τ) = χ₋₈(x) λ θ₄(√−2), (157) at odd b
  (e) T(τ)² = iχ₋₄(y) λ³ |T(τ)|²/n^(3/2)

Controls: +iχ(2f) in (a), the first power of θ₀(Mz)/θ₀(n²z) in (a), and no i in (e).

usage: uv run --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase159.py [--max 200]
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=200)
    args = ap.parse_args()
    th4 = mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(2)))
    c = dict(rows=0, primes=0, a=0, a_ctl=0, a_pow=0, b=0, c=0, d=0, e=0, e_ctl=0)
    for composite in (False, True):
        for n, fs in moduli(args.max, composite):
            if n % 8 != 3:
                continue
            for b0 in roots(n):
                b = lift(b0, n, 2, 1)
                x, y = lam(n, b0)
                m = (b * b + 2) // (n * n)
                l2 = (x * x - 2 * y * y, 2 * x * y)
                e = (b * l2[1] + l2[0]) // (n * n)
                f = -x * y
                A, B, C = n * n * e, -e * b - f * m, 4 * n * n * f
                tau = mp.mpc(b, mp.sqrt(2)) / (2 * n * n)
                K = int(mp.sqrt(40 * 2.31 / (2 * mp.pi * tau.imag * 0.5))) + 5

                def tsum(z, w):
                    return mp.fsum(w(k) * mp.expjpi(2 * k * k * z) for k in range(-K, K + 1))

                def T(z):
                    return tsum(z, lambda k: k * jacobi(k, n))

                def th0(z):
                    return tsum(z, lambda k: 1)

                def Mz(z):
                    return (A * z + B) / (C * z + A)

                c["rows"] += 1
                c["primes"] += not composite
                kap = -1j * jacobi(2 * f, n)
                good = ctl = pw = True
                for dz in (mp.mpc(0, 0.3), mp.mpc(0.4, 0.2)):
                    z = tau + dz * tau.imag
                    w = Mz(z)
                    q = th0(w) / th0(n * n * z)
                    r = T(w) / T(z) * mp.mpf(n) ** 1.5
                    good &= abs(r - kap * q ** 3) < 1e-20 * abs(r)
                    ctl &= abs(r + kap * q ** 3) < 1e-20 * abs(r)
                    pw &= abs(r - kap * q * abs(q) ** 2) < 1e-20 * abs(r)
                c["a"] += good
                c["a_ctl"] += ctl
                c["a_pow"] += pw
                c["b"] += e % 4 == 1 and A * A - B * C == n ** 2 and abs(Mz(tau) + mp.conj(tau)) < 1e-30
                c["c"] += jacobi(2 * f, n) == chi8m(x) * chi4(y)
                L = mp.mpc(x, y * mp.sqrt(2))
                c["d"] += abs(th0(tau) - chi8m(x) * L * th4) < 1e-25
                t = T(tau)
                rhs = L ** 3 * abs(t) ** 2 / mp.mpf(n) ** 1.5
                c["e"] += abs(t * t - 1j * chi4(y) * rhs) < 1e-20 * abs(rhs)
                c["e_ctl"] += abs(t * t - chi4(y) * rhs) < 1e-20 * abs(rhs)
    print(f"squarefree n ≡ 3 mod 8 below {args.max:,}, b odd: {c['rows']} (n, b), {c['primes']} at primes")
    print(f"(a) T(Mz)/T(z) = −iχ(2f) n^(−3/2) (θ₀(Mz)/θ₀(n²z))³ at two points: {c['a']} "
          f"(controls +iχ(2f): {c['a_ctl']}; first power: {c['a_pow']})")
    print(f"(b) e ≡ 1 mod 4, det M = n², Mτ = −τ̄: {c['b']}")
    print(f"(c) χ(2f) = χ₋₈(x) χ₋₄(y): {c['c']}")
    print(f"(d) θ₀(τ) = χ₋₈(x) λ θ₄(√−2): {c['d']}")
    print(f"(e) T(τ)² = iχ₋₄(y) λ³ |T(τ)|²/n^(3/2): {c['e']} (control, no i: {c['e_ctl']})")


if __name__ == "__main__":
    main()
