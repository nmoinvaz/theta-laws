"""Laws (11), (12) on the theta side: the arithmetic identities left after Prop A and Prop B (hexagonal case).

With τ = (b+√−3)/(2p²), τ+½, q | b − √−3 (q ≡ 1 mod 3, N q = p), q* = εq ≡ 1 mod 2√−3 (q* = s + tω, s odd, t even, s+t
≡ 1 mod 3),
w ≡ q* mod q̄, R^6 = −i·27/1024 for R = conj(κ')/(2πi θ₃(√−3)²), R^k = 3^m 2^(−5(p−1)/6) (−i)^((p−1)/12), the chain
gives, mod 𝔓 | q̄
(√−3 ↦ −b, ω ↦ (−1−b)/2, i ↦ ι, ι² = −1, √3 ↦ σ = −b/ι, ζ₁₂ = −iω):
   2√3 M_p  ≡ C_p T_{θ4}(√−3),   C_p  = 2^m ε (w/p) / ((2/𝔓₀)₁₂ R^k (−√−3/q)₂)
   2 M'_p   ≡ C'_p T_{θ3}(√−3),  C'_p = (−2/p)(2w/p) 2^(m−k) ε / ((2/q)₃ R^k (−√−3/q)₂)
and (11), (12) read  C_p ≡ (3/ι)^m,  C'_p ≡ (2/p)(−96/ι)^m   [(12) mod q̄ = conjugate of the statement mod q].
(2/𝔓₀)₁₂ = ζ₁₂^j with ζ₁₂ ↦ −βω_q at 𝔓₀ | q, β = ((p−1)/2)!;  (2/q)₃ = ω^j, ω_q^j ≡ 2^((p−1)/3).
Controls: drop ε; drop (w/p); R^k without (−i)^n; (2/q)₃ for its inverse.   usage: python hex_arith_check.py"""

import os
import sys
import math


def isprime(n):
    return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1



def hmul(u, v):
    return u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1]


def hnorm(u):
    return u[0] ** 2 - u[0] * u[1] + u[1] ** 2


def hconj(u):
    return u[0] - u[1], -u[1]


def hdiv(a, g):
    """a/g in Z[ω] or None"""
    n = hnorm(g)
    c = hmul(a, hconj(g))
    return (c[0] // n, c[1] // n) if c[0] % n == 0 and c[1] % n == 0 else None


UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]  # ±1, ±ω, ±ω²  (ω² = −1−ω)


def main():
    cnt = {}

    def tally(key, ok):
        cnt.setdefault(key, [0, 0])
        cnt[key][1] += 1
        cnt[key][0] += bool(ok)

    for p in (p for p in range(13, 500, 12) if isprime(p)):
        n12 = (p - 1) // 12
        m = (p - 1) // 4
        k = (p - 1) // 2
        b = next(b for b in range(1, 4 * p * p, 2) if (b * b + 3) % (4 * p * p) == 0)
        g = ((b - 1) // 2, -1)  # (b − √−3)/2 = (b−1)/2 − ω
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
        eps = next(u for u in UNITS if hmul(u, q) == qs)
        wc, wq = (-1 - b) * pow(2, -1, p) % p, (-1 + b) * pow(2, -1, p) % p  # ω at q̄ and at q

        def ev(u, om):
            return (u[0] + u[1] * om) % p

        assert ev(q, wq) == 0 and ev(hconj(q), wc) == 0
        beta = math.factorial(k) % p
        z0 = (-beta * wq) % p
        assert pow(z0, 12, p) == 1 and pow(z0, 6, p) != 1 and pow(z0, 4, p) != 1
        j12 = next(j for j in range(12) if pow(z0, j, p) == pow(2, (p - 1) // 12, p))
        j3 = next(j for j in range(3) if pow(wq, j, p) == pow(2, (p - 1) // 3, p))
        sw = ev(qs, wc)  # w ≡ q* mod q̄
        leg_b = legendre(-b, p)  # (−√−3/q)₂, √−3 ≡ b mod q
        for iota in (beta, p - beta):
            sig = (-b) * pow(iota, -1, p) % p  # √3 ↦ σ, ισ = √−3 ↦ −b
            assert sig * sig % p == 3
            zc = (-iota * wc) % p  # ζ₁₂ = −iω
            Rk = pow(3, m, p) * pow(2, -5 * (p - 1) // 6, p) % p * pow(-iota, n12, p) % p
            Rk_no_i = pow(3, m, p) * pow(2, -5 * (p - 1) // 6, p) % p
            e_ = ev(eps, wc)

            def inv(x):
                return pow(x, -1, p)

            def C11(use_eps=True, use_w=True, rk=Rk):
                return (
                    pow(2, m, p)
                    * (e_ if use_eps else 1)
                    * (legendre(sw, p) if use_w else 1)
                    * inv(pow(zc, j12, p) * rk * leg_b)
                    % p
                )

            tgt11 = pow(3 * inv(iota), m, p)

            def C12(use_eps=True, use_w=True, c3inv=False):
                c3 = pow(wc, j3, p)
                c3 = inv(c3) if c3inv else c3
                return (
                    legendre(-2, p)
                    * (legendre(2 * sw, p) if use_w else 1)
                    * pow(2, m - k, p)
                    * (e_ if use_eps else 1)
                    * 1
                    * inv(c3 * Rk * leg_b)
                    % p
                )

            tgt12 = legendre(2, p) * pow(-96 * inv(iota), m, p) % p
            cls = "p=1 mod 24" if p % 24 == 1 else "p=13 mod 24"
            tag = "i=β" if iota == beta else "i=−β"
            tally((11, cls, tag), C11() == tgt11)
            tally((12, cls, tag), C12() == tgt12)
            tally(("ctl11 no ε", cls, tag), C11(use_eps=False) == tgt11)
            tally(("ctl11 no (w/p)", cls, tag), C11(use_w=False) == tgt11)
            tally(("ctl11 R without (−i)^n", cls, tag), C11(rk=Rk_no_i) == tgt11)
            tally(("ctl12 no ε", cls, tag), C12(use_eps=False) == tgt12)
            tally(("ctl12 no (2w/p)", cls, tag), C12(use_w=False) == tgt12)
            tally(("ctl12 (2/q)₃⁻¹", cls, tag), C12(c3inv=True) == tgt12)
    for kk, (a, n) in sorted(cnt.items(), key=lambda t: str(t[0])):
        print(kk, f"{a}/{n}")


if __name__ == "__main__":
    main()
