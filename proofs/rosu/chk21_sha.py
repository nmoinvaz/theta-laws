"""S'_p = L(E',1)/(c Omega_D) for E': x^3+y^3 = p^2 (Y^2 = X^3 - 432 p^4), with PARI.
usage: python proofs/rosu/chk21_sha.py [--max 2000]"""

import os
import sys
import math
import argparse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from base import primes, sums
import cypari2

ap = argparse.ArgumentParser()
ap.add_argument("--max", type=int, default=2000)
A_ = ap.parse_args()
pari = cypari2.Pari()
pari.set_real_precision(30)
G = float(pari.gamma(pari("1/3")))
n = ok_c = ok_om = ok_sq = ok_int = nz = 0
tam = {}
for p in primes(A_.max):
    Rm, Rp, w1 = sums(p)
    S2 = abs(Rp) ** 2 / (27 * p ** (1 / 3))  # S'_p = |R'_p|^2/(27 p^(1/3)),  R'_p = R_+
    E = pari.ellinit([0, 0, 0, 0, -432 * p**4])
    loc = {q: int(pari.elllocalred(E, q)[3]) for q in (2, 3, p)}  # local Tamagawa numbers c_l
    tot = int(pari.ellglobalred(E)[2])
    N = int(pari.ellglobalred(E)[0])
    tam[(loc[3], loc[p], loc[2], tot, N == 27 * p * p)] = tam.get((loc[3], loc[p], loc[2], tot, N == 27 * p * p), 0) + 1
    L = float(pari.lfun(E, 1))
    OmD = math.sqrt(3) * G**3 / (6 * math.pi * (p * p) ** (1 / 3))
    n += 1
    ok_c += abs(S2 - L / (9 * OmD)) < 1e-8  # c = 9
    ok_om += abs(L / (9 * OmD) - L / float(pari.ellbsd(E))) < 1e-8
    ok_int += abs(S2 - round(S2)) < 1e-8
    ok_sq += abs(S2 - round(S2)) < 1e-8 and math.isqrt(round(S2)) ** 2 == round(S2)
print(f"p = 1 mod 9 below {A_.max}: {n}")
print(
    f"S'_p = L(E',1)/(9 Omega_D), Omega_D = sqrt3 Gamma(1/3)^3/(6 pi D^(1/3)), D = p^2: {ok_c}/{n}; "
    f"= L/ellbsd: {ok_om}/{n}"
)
print(f"S'_p integer: {ok_int}/{n}; perfect square: {ok_sq}/{n}")
print("(c_3, c_p, c_2, product, N = 27 p^2) -> count:", tam)
