"""Hexagonal checks for Prop A's inputs:
 (L) Ann_{Z[ω]}(1/p²) on C/(Z + Zτ) = (q̄²): τ = (b+√−3)/(2p²) and (b+p²+√−3)/(2p²);  {x + yω : x ≡ y(1+b')/2 mod p²};
 control q².
 (D) ∂^mΘ(τ)     = 2^m q*^(1+4m) ∂^mθ₄(√−3),         m = 0..5 and (p−1)/4
     ∂^mΘ(τ+½)   = (−2/p) 2^m q*^(1+4m) ∂^mθ₃(√−3);  controls: q̄* for q*, 2^(−m).
usage: uv run --with mpmath --with numpy --with cypari2 python proofs/katz/hex_chain_check.py"""

import os
import sys
import math
import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import isprime, legendre
from chain_check import D_vals, dpow
from hex_arith_check import hmul, hnorm, hconj, hdiv, UNITS

mp.mp.dps = 80


def thd(sign, z, mmax, K):
    """D^j of θ₃ (sign=+1) or θ₄ (sign=−1) in the variable z (θ(z) = Σ ± e^{πi n² z}), D = (1/2πi) d/dz"""
    out = []
    for j in range(mmax + 1):
        s = mp.mpf(0)
        for n in range(-K, K + 1):
            if n == 0 and j > 0:
                continue
            s += (sign if n % 2 else 1) ** (1) * (mp.mpf(n * n) / 2) ** j * mp.e ** (1j * mp.pi * n * n * z)
        out.append(s)
    return out


def main():
    cnt = dict(Ln=0, L=0, L_ctl=0, Dn=0, D=0, D_ctl1=0, D_ctl2=0)
    W = mp.e ** (2j * mp.pi / 3)
    for p in (p for p in range(13, 120, 12) if isprime(p)):
        m4 = (p - 1) // 4
        b = next(b for b in range(1, 4 * p * p, 2) if (b * b + 3) % (4 * p * p) == 0)
        g = ((b - 1) // 2, -1)
        ar = math.isqrt(2 * p) + 3
        q = next(
            (x, y)
            for x in range(-ar, ar + 1)
            for y in range(-ar, ar + 1)
            if hnorm((x, y)) == p and hdiv(g, (x, y)) is not None and (x - 1) % 3 == 0 and y % 3 == 0
        )
        qs = next(
            hmul(u, q)
            for u in UNITS
            if hmul(u, q)[0] % 2 == 1 and hmul(u, q)[1] % 2 == 0 and (hmul(u, q)[0] + hmul(u, q)[1] - 1) % 3 == 0
        )
        qb = hconj(q)
        qb2, q2 = hmul(qb, qb), hmul(q, q)
        for bb in (b, b + p * p):
            # (L): generators of Ann: (p², 0) and ((1+bb)/2, 1)
            gens = [(p * p, 0), ((1 + bb) * pow(2, -1, p * p) % (p * p), 1)]  # p-adically: x ≡ y(1+b')/2 mod p²
            cnt["Ln"] += 1
            cnt["L"] += all(hdiv(x, qb2) is not None for x in gens)
            cnt["L_ctl"] += all(hdiv(x, q2) is not None for x in gens)
        s3 = mp.sqrt(3)
        qsc = mp.mpf(qs[0]) + qs[1] * W
        qsb = mp.conj(qsc)
        th4d = thd(-1, mp.mpc(0, 1) * s3, max(m4, 5), 12)
        th3d = thd(1, mp.mpc(0, 1) * s3, max(m4, 5), 12)
        for tag, bb, dd, sgn in (("τ", b, th4d, 1), ("τ+½", b + p * p, th3d, legendre(-2, p))):
            tau = mp.mpc(bb, s3) / (2 * p * p)
            K = int(math.sqrt(80 * 2.31 * 2 * p * p / (2 * math.pi * s3))) + 5
            Dv = D_vals(tau, 0.5, max(m4, 5), K)
            for m in list(range(0, 6)) + [m4]:
                lhs = dpow(Dv, mp.mpf(1) / 2, m, tau)
                rhs = dpow(dd, mp.mpf(1) / 2, m, mp.mpc(0, 1) * s3)
                if abs(rhs) < mp.mpf(10) ** -50:
                    continue
                cnt["Dn"] += 1
                cnt["D"] += abs(lhs / (sgn * 2**m * qsc ** (1 + 4 * m) * rhs) - 1) < mp.mpf(10) ** -25
                cnt["D_ctl1"] += abs(lhs / (sgn * 2**m * qsb ** (1 + 4 * m) * rhs) - 1) < mp.mpf(10) ** -25
                cnt["D_ctl2"] += abs(lhs / (sgn * 2 ** (-m) * qsc ** (1 + 4 * m) * rhs) - 1) < mp.mpf(10) ** -25
        print(p, "done", flush=True)
    print(f"(L) Ann(1/p²) = (q̄²): {cnt['L']} of {cnt['Ln']}; control q²: {cnt['L_ctl']}")
    print(
        f"(D) automorphy of ∂^mΘ at τ, τ+½: {cnt['D']} of {cnt['Dn']}; controls q̄*: {cnt['D_ctl1']}, "
        f"2^(−m): {cnt['D_ctl2']}"
    )


if __name__ == "__main__":
    main()
