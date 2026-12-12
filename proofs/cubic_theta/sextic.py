"""The T congruence of (22), at p ≡ 1 mod 36, from the steps of the proof of (15) with φ = (·/π_1)_6 for χ.

    (R) R_φ = −φ(6)⁻¹ π̄_1 η_φ(z_R)/η(z_R), and the same for φ̄, with η_φ(z) = Σ_{m ≡ −1 (6)} φ(m)(−1)^((m+1)/6)
        e^(2πi m² z/24); so T = R_φ R_φ̄/(9π̄_1) = π̄_1 η_φ η_φ̄/(9η²) at z_R.
    (Q) φ(k) = e^(πij/3) when k^((p−1)/6) ≡ (−w1²)^j, and w1 ≡ ω mod π_1, so φ(k) ≡ k^((p−1)/6) mod π_1. Then
        f_φ ≡ D^((p−1)/12) f and f_φ̄ ≡ D^(5(p−1)/12) f, with Taylor indices 3(p−1)/36 and 15(p−1)/36: the
        B_((p−1)/36) and B_(5(p−1)/36) of RVZ.
    (A) 9T ≡ B_((p−1)/36) B_(5(p−1)/36) mod p, with T the exact integer.
Controls: (R) without φ(6); (Q) w1 ≡ ω mod π̄_1; (A) −B B.
usage: python sextic.py [pmax], default 1600
"""

import math
import os
import sys

import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import isprime  # noqa: E402
from cubic import rvz_b  # noqa: E402
from fermat import point  # noqa: E402
from hexagon import W, primary  # noqa: E402
from sextic import Z6, sums  # noqa: E402


def eta_char(z, phi):
    """Σ over m ≡ −1 mod 6 of phi(m) (−1)^((m+1)/6) e^(2πi m² z/24)"""
    mmax = int(math.sqrt(24 * mp.mp.dps * 2.31 / (2 * math.pi * float(z.imag)))) + 12
    tot = mp.mpc(0)
    for m in range(-mmax - (-mmax + 1) % 6, mmax + 1, 6):
        tot += phi(m) * (-1) ** ((m + 1) // 6) * mp.e ** (2j * mp.pi * m * m * z / 24)
    return tot


def main(pmax):
    mp.mp.dps = 30
    tally = {k: [0, 0, 0] for k in "RQA"}
    for p in (q for q in range(37, pmax, 36) if isprime(q)):
        a, b_ = primary(p)
        b, w1 = point(p)
        pib = complex(-(a + b_ * W.conjugate()))
        pw = [pow((-w1 * w1) % p, j, p) for j in range(6)]

        def phi(k, e=1):
            return 0 if k % p == 0 else complex(Z6) ** (e * pw.index(pow(k % p, (p - 1) // 6, p)))

        z = mp.mpc(-b, math.sqrt(3)) / 2 / (3 * p * p)
        eta = eta_char(z, lambda m: 1)
        e1, e5 = eta_char(z, phi), eta_char(z, lambda m: phi(m, 5))
        (R1, R5), _, _ = sums(p, False)
        ok = (
            abs(R1 - complex(-pib * e1 / eta / phi(6))) < 1e-8 and abs(R5 - complex(-pib * e5 / eta / phi(6, 5))) < 1e-8
        )
        ct = abs(R1 - complex(-pib * e1 / eta)) < 1e-8 and abs(R1) > 1e-6
        T = R1 * R5 / (9 * pib)
        Tc = complex(pib * e1 * e5 / (9 * eta * eta))
        tally["R"][0] += ok and abs(T - Tc) < 1e-8
        tally["R"][1] += 1
        tally["R"][2] += ct
        c, d = -a, -b_  # π_1 = c + dω
        tally["Q"][0] += (c + d * w1) % p == 0
        tally["Q"][1] += 1
        tally["Q"][2] += (c + d * w1 * w1) % p == 0
        t = round(T.real)
        assert abs(T - t) < 1e-6
        B1, B5 = rvz_b((p - 1) // 36, p), rvz_b(5 * (p - 1) // 36, p)
        tally["A"][0] += (9 * t - B1 * B5) % p == 0
        tally["A"][1] += 1
        tally["A"][2] += (9 * t + B1 * B5) % p == 0 and t % p != 0
        print(f"p={p}: T = {t}, 9T mod p = {9 * t % p}, B B' mod p = {B1 * B5 % p}", flush=True)
    for key, text in (
        ("R", "R_φ, R_φ̄ and T through η_φ at z_R"),
        ("Q", "w1 ≡ ω mod π_1, so φ(k) ≡ k^((p−1)/6) mod π_1"),
        ("A", "9T ≡ B_((p−1)/36) B_(5(p−1)/36) mod p"),
    ):
        ok, n, ct = tally[key]
        print(f"({key}) {text}: {ok} of {n}; control: {ct} of {n}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1600)
