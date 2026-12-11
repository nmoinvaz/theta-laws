"""Checks for the proof of (21), line 1 (psi = chibar).
usage: python proofs/rosu/chk21.py [--full 800] [--final 2000]"""

import argparse
import math

from base import W, gauss3, primes, sums
from setup14 import C, Rsum, cnt, nA, pick_b
from t2 import chi_table

ap = argparse.ArgumentParser()
ap.add_argument("--full", type=int, default=800)
ap.add_argument("--final", type=int, default=2000)
A_ = ap.parse_args()
# ---- global, psi = chibar, full sums
for p in primes(A_.full):
    a, b_, w1, b = pick_b(p)
    pi = -(a + b_ * W)
    wb = w1 * w1 % p
    g = gauss3(p, wb)
    tab = {k: v.conjugate() for k, v in chi_table(p, w1).items()}  # psi = chibar = (./pi_1)_3
    a_A, m_A, n_A = nA(p, b, True)
    Rp = Rsum(p, tab, -b, 1, 1)
    Rs = Rsum(p, tab, -3 * b, 3, 1)
    RA = Rsum(p, tab, -b, 1, a_A)
    if abs(Rp) < 1e-9 and abs(RA) < 1e-9:
        cnt("zero cases (R'_p = 0)", True)
        continue
    ch3 = tab[3].conjugate()  # chi(3)

    def E(x, y):
        return abs(x - y) < 1e-7 * max(1, abs(x))

    cnt("(G1') R'_A = R'_p", E(RA, Rp))
    cnt("(G1')c R'_A = chi(3) R'_p (control)", E(RA, ch3 * Rp))
    cnt("(E1') R'^# = chi(3) (pibar/g) conj(R'_A)", E(Rs, ch3 * pi.conjugate() / g * RA.conjugate()))
    cnt("(E1')c chibar(3) instead (control)", E(Rs, ch3.conjugate() * pi.conjugate() / g * RA.conjugate()))
    cnt("(L4.13') R'^# = chibar(3) R'_p", E(Rs, ch3.conjugate() * Rp))
    cnt("(L4.13')c chi(3) (control)", E(Rs, ch3 * Rp))
    cnt("(B') conj(R'_p) = chi(3) (g/pibar) R'_p", E(Rp.conjugate(), ch3 * g / pi.conjugate() * Rp))
    cnt("(B')c chibar(3) instead (control)", E(Rp.conjugate(), ch3.conjugate() * g / pi.conjugate() * Rp))
    # (21) line 1: u' = R'_p p^(1/3)/g = 3 sqrt(-3) w^(-(a+1)/3) t', t' integer, t'^2 = |R'|^2/(27 p^(1/3))
    u = Rp * p ** (1 / 3) / g / (3j * math.sqrt(3) * W ** ((-(a + 1) // 3) % 3))
    S2 = abs(Rp) ** 2 / (27 * p ** (1 / 3))
    ok = (
        abs(u.imag) < 1e-6
        and abs(u.real - round(u.real)) < 1e-6
        and round(u.real) ** 2 == round(S2)
        and abs(S2 - round(S2)) < 1e-6
    )
    cnt("(21.1) t' = u'/(3 sqrt-3 w^(-(a+1)/3)) integer, t'^2 = S'_p", ok)
    u2 = Rp * p ** (1 / 3) / g / (3j * math.sqrt(3) * W ** (((a + 1) // 3) % 3))
    cnt("(21.1)c with w^(+(a+1)/3) (control)", abs(u2.imag) < 1e-6 and abs(u2.real - round(u2.real)) < 1e-6)
for k, (x, n) in C.items():
    print(f"{k}: {x}/{n}")
C.clear()
# ---- G1, G2 per r with psi irrelevant (same f_r identities as in chk14); skip.
# ---- (21.1) over a larger range with cubic.rosu only (R_+ = R'_p)
for p in primes(A_.final):
    a, b_, w1, b = pick_b(p)
    Rm, Rpl, _ = sums(p)
    g = gauss3(p, w1 * w1 % p)
    S2 = abs(Rpl) ** 2 / (27 * p ** (1 / 3))
    if round(S2) == 0:
        cnt("zero cases (S'_p = 0)", True)
        continue
    for nm, jj in (("", -(a + 1) // 3), ("c (control, w^(+(a+1)/3))", (a + 1) // 3)):
        u = Rpl * p ** (1 / 3) / g / (3j * math.sqrt(3) * W ** (jj % 3))
        cnt(
            "(21.1)" + nm, abs(u.imag) < 1e-6 and abs(u.real - round(u.real)) < 1e-6 and round(u.real) ** 2 == round(S2)
        )
for k, (x, n) in C.items():
    print(f"{k}: {x}/{n}")
