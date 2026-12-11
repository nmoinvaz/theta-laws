"""S'_p = L(E',1)/(9 Omega_D) from law (20), for E': x^3+y^3 = p^2.  usage: python proofs/rosu/chk21_L.py [--max 2000]

R'_p = theta_phi/theta_0 with phi = (./pi_1)_3, and theta_0(tau) = eta(tau/3). tau_R/3 has discriminant -3, so
|theta_0(tau_R)|^2 = sqrt3 |eta(omega)|^2 = 3^(3/4) Gamma(1/3)^3/(4 pi^2) by Chowla-Selberg. Law (20) then gives
L(F x phi, 1) = 2 pi |theta_phi|^2/(9 3^(1/4) p) = 9 Omega_D S'_p, D = p^2. Checks, with PARI's L(E', 1):
(a) the theta_0 value; (b) L(E', 1) = 2 pi |theta_phi|^2/(9 3^(1/4) p) for phi = (./pi_1)_3, control (./pibar_1)_3."""

import argparse
import math
import os
import sys

import cypari2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import isprime
from cubic import rosu, theta_r
from hexagon import primary

ap = argparse.ArgumentParser()
ap.add_argument("--max", type=int, default=2000)
A_ = ap.parse_args()
pari = cypari2.Pari()
G = float(pari.gamma(pari("1/3")))
TH0 = 3**0.75 * G**3 / (4 * math.pi**2)
c = dict(n=0, th0=0, th0_ctl=0, L=0, L_ctl=0, zero=0)
for p in (p for p in range(19, A_.max, 18) if isprime(p)):
    a, b_ = primary(p)
    good, bad, _ = rosu(p, a, b_)
    c_, d = -a, -b_
    s, t = c_ * c_ - d * d, 2 * c_ * d - d * d
    w2 = (-s * pow(t, -1, p * p)) % (p * p)
    b0 = (2 * w2 + 1) % (p * p)
    b = next(x for x in range(b0, b0 + 6 * p * p + 1, p * p) if x % 2 == 1 and x % 3 == 0)
    th0 = abs(theta_r(p, 0, b)) ** 2
    c["n"] += 1
    c["th0"] += abs(th0 - TH0) < 1e-9
    c["th0_ctl"] += abs(th0 - TH0 / math.sqrt(3)) < 1e-9
    L = float(pari.lfun(pari.ellinit([0, 0, 0, 0, -432 * p**4]), 1))
    val = [2 * math.pi * abs(R) ** 2 * th0 / (9 * 3**0.25 * p) for R in (bad, good)]  # (./pi_1)_3 first
    if abs(L) < 1e-9:
        c["zero"] += 1
        continue
    c["L"] += abs(L - val[0]) < 1e-8
    c["L_ctl"] += abs(L - val[1]) < 1e-8
nz = c["n"] - c["zero"]
print(f"p = 1 mod 9 below {A_.max}: {c['n']}")
print(f"(a) |theta_0(tau_R)|^2 = 3^(3/4) Gamma(1/3)^3/(4 pi^2): {c['th0']}/{c['n']}; "
      f"without sqrt3 (control): {c['th0_ctl']}")
print(f"(b) L(E', 1) = 2 pi |theta_phi|^2/(9 3^(1/4) p), phi = (./pi_1)_3: {c['L']}/{nz} nonzero, "
      f"L = 0 at {c['zero']}; phi = (./pibar_1)_3 (control): {c['L_ctl']}/{nz}")
