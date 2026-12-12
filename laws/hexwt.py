"""Law 39: the counts of (29) for the twists by p, −p and −2p mod p, from one central value of weight p + 1.

ψ is the Hecke character of y² = x³ + 1 (36a1) over Q(ω), and Ω its real period, as in (29). For the Dirichlet
characters χ = 1, (−4/·), (8/·), (−8/·) let s_χ = 1, √3, √2, √6 and Ω_χ = Ω/s_χ. For p prime and k = (p + 1)/2, let

    X_χ(p) = (k − 1)! · (π/√3)^(k−1) · L(ψ^(2k−1) ⊗ χ, k) / Ω_χ^(2k−1),

a rational number. With I, J, K the ternary counts of (29) and c₂ as there, at p ≡ 1 mod 4 and t = (p − 1)/4:

    (39) X_1(p)    ≡ 3^(−t) · c₂ (J(p) − 2K(p))² / (4 (3 − (p/3)))          (mod p)
         X_−4(p)   ≡ 3^(−t) · (I(p) − J(p))² / (4 (3 − (p/3)))
         X_−8(p)   ≡ 3^(−t) · (I(2p) − J(2p))² / (4 (3 − (2p/3)))

and at p ≡ 3 mod 4

         X_8(p)    ≡ 3^((p−3)/4) · (I(2p) − J(2p))² / (4 (3 − (2p/3)))

By (29) the right sides are √p L(E^(p), 1)/Ω, √3·√p L(E^(−p), 1)/Ω and √3·√(2p) L(E^(−2p), 1)/Ω, times the power
of 3. ψ^(2k−1) ⊗ χ ⊗ (·/p) has the twist of ψ by χ·(·/p) as its weight-2 analog: p, −p, −2p and −2p.

The script takes L(ψ^(2k−1) ⊗ χ, k) from PARI's lfun on the coefficients of ψ^(2k−1) ⊗ χ, a form of weight 2k and
level 36, 144 or 576. It reads X_χ(p) as a fraction with denominator a product of powers of 2 and 3, and checks (39)
at every prime 5 ≤ p < --max.

Controls: without the power of 3; 2π for π; s_χ for s_χ^(2k−1); the counts of another line: I(p) − J(p) with the
constant of the first line in the first line, J(p) − 2K(p) with that of the second in the second and third, and
I(p) − J(p) in the fourth.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/hexwt.py [--max 600] [--jobs 4]
"""

import argparse
import multiprocessing
from collections import Counter
from fractions import Fraction

from common import isprime, legendre
from hexsign_count import count

S2 = {"1": 1, "-4": 3, "8": 2, "-8": 6}                                 # s_χ²
COND = {"1": 36, "-4": 144, "8": 576, "-8": 576}


def weight(job):
    """X_χ(p) as a fraction, whether its denominator is a product of 2s and 3s, and the functional equation check"""
    p, chi = job
    try:
        from hecke import central, pari
        k = (p + 1) // 2
        digits = 100 + 5 * k
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        L, feq = central(3, k, chi, COND[chi], bits)
        base = pari(f"my(om = real(ellinit([0,0,0,0,1]).omega[1]));"
                    f"({k}-1)!*(Pi/sqrt(3))^{k - 1}*sqrt({S2[chi]})^{2 * k - 1}/om^{2 * k - 1}")
        x = L * base
        q = pari.bestappr(x, pari(10) ** (2 * digits // 5))
        den = int(pari.denominator(q))
        while den % 2 == 0:
            den //= 2
        while den % 3 == 0:
            den //= 3
        ok = den == 1 and bool(pari.abs(x - q) < pari(10) ** (-digits // 5))
        return p, chi, str(q), ok, feq
    except Exception as e:                                              # PARI errors do not unpickle in the pool
        return p, chi, str(e), False, 0


def counts(p):
    i_ = {m: count(m, 1, 36) for m in (p, 2 * p)}                       # I, J, K of (29)
    j_ = {m: count(m, 4, 9) for m in (p, 2 * p)}
    k_ = count(p, 9, 16)
    c2 = 3 if p % 8 == 1 else 1
    s3 = 4 * (3 - legendre(p, 3))
    s6 = 4 * (3 - legendre(2 * p, 3))
    jk, ij, ij2 = j_[p] - 2 * k_, i_[p] - j_[p], i_[2 * p] - j_[2 * p]
    return {"1": (jk, Fraction(c2, s3), ij), "-4": (ij, Fraction(1, s3), jk), "-8": (ij2, Fraction(1, s6), jk),
            "8": (ij2, Fraction(1, s6), ij)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=600)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    jobs = [(p, chi) for p in range(5, args.max) if isprime(p) for chi in (("1", "-4", "-8") if p % 4 == 1 else ("8",))]
    with multiprocessing.Pool(args.jobs) as pool:
        res = list(pool.imap_unordered(weight, jobs[::-1]))
    bad = [(p, chi, q) for p, chi, q, ok, feq in res if not ok]
    assert not bad, bad
    feq = max(r[4] for r in res)
    c = Counter()
    for p, chi, q, ok, _ in sorted(res):
        x = Fraction(q)
        xm = x.numerator * pow(x.denominator, -1, p) % p
        k = (p + 1) // 2
        t = (p - 1) // 4 if p % 4 == 1 else -((p - 3) // 4)
        D, A, other = counts(p)[chi]

        def holds(y, e=-t, d=D):
            return (y - pow(3, e % (p - 1), p) * A.numerator * pow(A.denominator, -1, p) * d * d) % p == 0

        c[chi] += 1
        c[chi, "zero"] += D == 0
        c[chi, "ok"] += holds(xm)
        c[chi, "zeros"] += D == 0 and xm == 0
        c[chi, "no3"] += holds(xm, 0)
        c[chi, "2pi"] += holds(xm * pow(2, k - 1, p) % p)
        c[chi, "s"] += holds(xm * pow(S2[chi], -(k - 1) % (p - 1), p) % p)
        c[chi, "other"] += holds(xm, -t, other)
    print(f"(39) at the primes 5 ≤ p < {args.max}, k = (p + 1)/2; every X_χ(p) a fraction with denominator 2^a 3^b; "
          f"functional equations to 2^{feq}")
    print("  line              primes  zero  (39)       p | X at zeros  controls: no 3^t  2π for π  s_χ  other counts")
    for chi, name in (("1", "X_1, p ≡ 1 mod 4"), ("-4", "X_−4, p ≡ 1 mod 4"), ("-8", "X_−8, p ≡ 1 mod 4"),
                      ("8", "X_8, p ≡ 3 mod 4")):
        n = c[chi]
        print(f"  {name:17s} {n:6d} {c[chi, 'zero']:5d}  {c[chi, 'ok']:4d}/{n:<4d}  {c[chi, 'zeros']:4d}/"
              f"{c[chi, 'zero']:<4d}               {c[chi, 'no3']:4d}  {c[chi, '2pi']:8d}  {c[chi, 's']:4d}  "
              f"{c[chi, 'other']:5d}")


if __name__ == "__main__":
    main()
