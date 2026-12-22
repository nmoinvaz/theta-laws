"""measured chi''(A) (Lemma 5.13 scalar on D'' = D_2 + D_d) against Stromberg Lemma 5.7 / Remark 5.11"""
import math
import sys

import cypari2
import numpy as np
from sympy import jacobi_symbol

sys.path.insert(0, "/home/sprite/w12/work")
sys.path.insert(0, "/home/sprite/w12/laws")
from t12_weil import Setup, make_A, word, phi_of  # noqa: E402
from inert_190_level import proof_rows  # noqa: E402


def kron(a, n):
    r = 1
    while n % 2 == 0:
        n //= 2
        r *= 0 if a % 2 == 0 else (1 if a % 8 in (1, 7) else -1)
    return r * jacobi_symbol(a % n, n) if n > 1 else r


def eps(dl):
    return 1 if dl % 4 == 1 else 1j


def chi_formula(A, sign, order):
    a, b, c, dl = A
    sgn = (-1 if c < 0 else 1)
    cs = kron(c, dl) if dl > 0 else kron(c, -dl) * (-1 if c < 0 and False else 1)
    m = order * 2 ** sign
    m1 = -1 if order % 4 == 3 else (1 if order % 4 == 1 else None)
    neg1 = kron(-1, order)
    return kron(dl, m) * cs ** sign * eps(dl) ** (1 - sign - neg1) if dl > 0 else None


d = int(sys.argv[1])
q = {11: 7, 19: 3, 43: 7, 67: 7}[d]
pari = cypari2.Pari()
G, mu, v = proof_rows(pari, d, q)[0]
S = Setup(pari, d, q, G, mu, v)
sig = S.D2.sigma
for pc in S.pieces:
    sig *= pc.sigma
sign = round(-np.angle(sig) * 4 / np.pi) % 8
order = 2 ** S.a2 * d ** sum(S.es)
print("d", d, "sigma''", sig, "sign''", sign, "|D''|", order)
N = 4 * d * d
for c, dl in [(N, 3), (N, 5), (2 * N, 7), (3 * N, 5), (N, 13), (5 * N, 11), (N * q, 9)]:
    if math.gcd(c, dl) != 1:
        continue
    A = make_A(c, dl)
    cq, c2, cd, info = S.run(A)
    chi_meas = c2 * cd / jacobi_symbol(dl % d, d) * jacobi_symbol(dl % d, d)
    # chi'' = c2 * (product of s_i) ; cd = (delta/d) * product of s_i
    chi_meas = c2 * cd * int(jacobi_symbol(dl % d, d))
    w = word(A)
    tau = complex(-dl / c, 1 / abs(c))
    phi = phi_of(w, tau)
    prin = np.sqrt(c * tau + dl)
    sgn = round((phi / prin).real)
    pred = chi_formula(A, sign, order)
    print(f" A = {A}: measured chi'' (branch of the word) = {complex(chi_meas):.4f}, branch sign {sgn:+d}, "
          f"principal-branch chi'' = {complex(chi_meas * sgn):.4f}, Stromberg Rem 5.11 = {pred}")
