"""
Lemma U of congruences-4.md: |U(p)| < p from an explicit p₀(d) on, so p | U ≠ 0 nowhere in (56).

U(p) = c p^¼ |L(φ, 1)| / (π |η(z_d)|²) with c = 1, and c = 1/√2 at d = 2, where U is n(p) of (55). φ has conductor
dp, so the approximate functional equation and the count of ideals of norm ≤ x give

    |U(p)| ≤ B(p) = 2c / (√D |η(z_d)|²) · p^¼ · (√(πA) + δ (ln(1 + A) + 2) + δ² (1 + √(π/A))),   A = √(Dp) / 2π,

D = |d_K| and δ the covering radius of O_K. B(p)/p decreases in p, so B(p) < p from its one root p₀ on.

The script prints p₀ for each of the seven fields, and at every prime p > 3 of (56) below p₀, e_k mod p exactly.
Where e_k ≢ 0, p ∤ U by (53), or by (55) at d = 2. It also prints U(p) there, from the L-value, and at every such
prime below --max the bound against U(p). As controls it counts the primes with |U| > √p, so the growth is that of
the bound, and with |U| ≥ p/4, so p₀ is not much too large. At p = 3, outside (53) and (55), U(3) is not an
integer at d = 11, nor n(3) at d = 2.

usage: uv run --with numpy --with sympy --with mpmath python proofs/congruences/ubound.py [--max 3000]
"""
import argparse
import math
import sys
from pathlib import Path

from mpmath import mp, mpf, sqrt, pi, log, exp, qp, mpc, findroot

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))
from common import isprime                                              # noqa: E402
from heegner import eis                                                 # noqa: E402
from heegner3 import FIELDS as CURVES, lvals, roots                               # noqa: E402

mp.dps = 30
FIELDS = (2, 7, 11, 19, 43, 67, 163)


def consts(d):
    """(D, δ, c, |η(z_d)|²) to 30 digits"""
    if d == 2:
        D, z, delta, c = 8, mpc(0, sqrt(2)), sqrt(3) / 2, 1 / sqrt(2)     # Z[√−2]: half the diagonal of 1 × √2
    else:
        D, z, delta, c = d, mpc(mpf(1) / 2, sqrt(d) / 2), mpf(1 + d) / (4 * sqrt(d)), mpf(1)   # circumradius
    eta2 = abs(exp(pi * 1j * z / 12) * qp(exp(2j * pi * z))) ** 2
    return D, delta, c, eta2


def bound(d, p):
    D, delta, c, eta2 = consts(d)
    A = sqrt(D * p) / (2 * pi)
    return 2 * c / (sqrt(D) * eta2) * p ** mpf(0.25) * (sqrt(pi * A) + delta * (log(1 + A) + 2)
                                                        + delta ** 2 * (1 + sqrt(pi / A)))


def p0(d):
    """the root of B(p) = p; B(p)/p decreases, so B(p) < p beyond it"""
    lo, hi = mpf(1), mpf(10) ** 8
    while bound(d, lo) <= lo:
        lo /= 2
    r = findroot(lambda p: bound(d, p) / p - 1, (lo, hi), solver="anderson")
    for q in (r * 1.001, r * 2, r * 10, r * 1e3):                       # a spot check of the decrease
        assert bound(d, q) < q
    return r


def U(d, p):
    """U(p) at both primes over p, as the nearest integers, and the larger distance to them"""
    us, err = [], 0.0
    eta2 = float(consts(d)[3])
    for t in roots(d, p):
        (L,), (chk,) = lvals(d, p, -t % p, 0)                          # z_d ≡ −t mod 𝔭
        u = p ** 0.25 * abs(L) / (math.pi * eta2) / (math.sqrt(2) if d == 2 else 1)
        us.append(round(u))
        err = max(err, abs(u - round(u)), chk)
    return us, err


def primes(d, top):
    m = 8 if d == 2 else 4
    return [p for p in range(5, top) if p % m == 3 and isprime(p) and p != d and roots(d, p)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    a = ap.parse_args()
    worst = 0.0
    for d in FIELDS:
        r = p0(d)
        ps = primes(d, a.max)
        below = [p for p in ps if bound(d, p) >= p]                     # B(p)/p decreases, so all with p < p₀
        print(f"d = {d}: p₀ = {float(r):.1f}, and at p = {a.max}, B(p)/p = {float(bound(d, a.max) / a.max):.3f}")
        bad, zeros, same, nonzero = [], 0, 0, 0
        for p in below:
            us, err = U(d, p)
            worst = max(worst, err)
            same += us[0] == us[1]
            u = us[0]
            c4 = CURVES[d][1]
            ek = c4 * pow(720, -1, p) % p if p == 7 else eis(p, (p + 1) // 2, *CURVES[d][1:])   # e₄ = c₄/720
            nonzero += ek != 0
            zeros += u == 0
            if u and u % p == 0:
                bad.append(p)
            print(f"  p = {p}: e_k mod p = {ek}, U = {u}")
        print(f"  below p₀: {len(below)} primes, e_k ≢ 0 mod p at {nonzero}; U the same at 𝔭 and 𝔭̄ at {same}, "
              f"U = 0 at {zeros}, p | U ≠ 0 at {len(bad)}")
        held, over_sqrt, over_q = 0, 0, 0
        ratio = 0.0
        for p in ps:
            us, err = U(d, p)
            worst = max(worst, err)
            u = abs(us[0])
            b = float(bound(d, p))
            held += u <= b
            ratio = max(ratio, u / b)
            over_sqrt += u > math.sqrt(p)
            over_q += 4 * u >= p
        print(f"  below {a.max}: |U| ≤ B(p) at {held} of {len(ps)}, max |U|/B(p) = {ratio:.3f}; "
              f"control: |U| > √p at {over_sqrt}, |U| ≥ p/4 at {over_q}")
    print(f"largest distance of U to an integer, or between cuts: {worst:.1e}")
    for d in (2, 11):
        eta2 = float(consts(d)[3])
        for t in roots(d, 3):
            (L,), _ = lvals(d, 3, -t % 3, 0)
            u = 3 ** 0.25 * abs(L) / (math.pi * eta2) / (math.sqrt(2) if d == 2 else 1)
            print(f"p = 3, d = {d}: {'n' if d == 2 else 'U'}(3) = {u:.12f}")


if __name__ == "__main__":
    main()
