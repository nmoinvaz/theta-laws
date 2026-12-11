# Lemma P: R_chi(w) = -chi(2) g Phi_chibar(-1/w)
# Lemma F: Theta_psi(z) = (-iz)^{-1/2} sqrt12/(6p) (12/p) psi(12) g(psi) Theta_psibar(-1/(9 p^2 z))
import math
from base import gauss3
from t2 import chi_table, setup
import cmath
import random


def theta_c(p, r, w, N=60):
    s = 0
    for n in range(-N, N + 1):
        x = n + r / p - 1 / 6
        s += (-1) ** n * cmath.exp(1j * math.pi * x * x * w)
    return s


def kron12(m):  # (12/m) for (m,6)=1
    m %= 12
    return {1: 1, 11: 1, 5: -1, 7: -1}.get(m, 0)


def Theta(psi, z, M=400):
    """sum over m in Z, (m,6)=1, psi(m) (12/m) e^{pi i m^2 z/4}; psi a function on integers (0 at multiples of p) or
    None"""
    s = 0
    for m in range(-M, M + 1):
        k = kron12(m)
        if k == 0:
            continue
        s += (psi(m) if psi else 1) * k * cmath.exp(1j * math.pi * m * m * z / 4)
    return s


random.seed(1)
tot = dict(P=0, Pc=0, F=0, Fc=0, n=0)
for p in (19, 37, 73):
    a, b_, w1, b = setup(p)
    tab = chi_table(p, w1)

    def chi(m):
        return tab[m % p] if m % p else 0

    def chib(m):
        return chi(m).conjugate() if m % p else 0

    g = gauss3(p, w1 * w1 % p)
    gb = g.conjugate()
    for _ in range(3):
        w = complex(random.uniform(-1, 1), random.uniform(0.35, 0.9))
        R = sum(
            tab[k] * theta_c(p, next(x for x in range(k, 6 * p, p) if x % 6 == 1), w) for k in range(1, p)
        ) / theta_c(p, 0, w)
        z = -1 / w
        rhs = -chi(2) * g * Theta(chib, z) / Theta(None, z)
        rhsc = -chib(2) * g * Theta(chib, z) / Theta(None, z)
        tot["P"] += abs(R - rhs) < 1e-8
        tot["Pc"] += abs(R - rhsc) < 1e-8
        # Fricke at z0 with Im moderate: need 9p^2 Im(z*) ... pick z = i*y with y large enough both sides converge
        z0 = complex(random.uniform(-0.3, 0.3), random.uniform(0.9, 1.4)) / (3 * p) * p  # Im ~ 1
        for psi, psib, gp in ((chi, chib, g), (chib, chi, gb)):
            lhs = Theta(psi, z0, 1200)
            zs = -1 / (9 * p * p * z0)
            # Theta at zs has small imaginary part ~ 1/(9p^2 Im z0): need many terms
            rh = (
                cmath.sqrt(1 / (-1j * z0))
                * math.sqrt(12)
                / (6 * p)
                * ((-1) ** ((p - 1) // 6))
                * psi(12)
                * gp
                * Theta(psib, zs, 6000)
            )
            rhc = cmath.sqrt(1 / (-1j * z0)) * math.sqrt(12) / (6 * p) * psi(12) * gp * Theta(psib, zs, 6000)
            tot["F"] += abs(lhs - rh) < 1e-8
            tot["Fc"] += abs(lhs - rhc) < 1e-8
            tot["n"] += 1
print(tot)
