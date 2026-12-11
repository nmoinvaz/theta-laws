"""Step 4: the period at tau_np, as in the period step of the theta-side proof, with pi_np for pi_p.
Lambda_{tau_N} = (s pi_N^2)^{-1} Lambda_{i/2} (law (2) at N = np), s = sign(Re pi_N^2); psi(z) = (1+i) varpi 2 s pi_N^2
z : E_{tau_N} -> sl-curve, degree 2.
P = 1/p, psi(P) = varpi u / conj(pi_p),  u = 2 s (1+i) pi_n^2 pi_p.
 (i)   prod_{a=1}^{(p-1)/2} sl(a varpi u / conj pi_p) = delta_p conj(P_p),  delta_p = (-1)^m ((1+r)/p), r = -b' mod p
 (ii)  nu^k = (-i)^m pi_N^(p-1) theta_3(i)^(p-1) * 1,  nu = s(1-i) varpi pi_N^2 / pi (the number pi), k=(p-1)/2   [exact
 complex identity]
 (iii) u(E, omega_0) = nu^-1 Theta^2(tau_N) = s zeta_8^(+-1) (unit), Theta(tau_N) = pi_N theta_3(i)   [law (2)]
Controls: -delta_p; u with pi_n instead of pi_n^2 (non-square symbol); (-i)^m -> i^m."""

import numpy as np
from base import bs, gmul, pgood, piof, Pprod, sl
from square import VARPI
from square import TH3
import mpmath as mp

mp.mp.dps = 30
st = dict(i=0, i_tot=0, i_c1=0, i_c2=0, ii=0, ii_tot=0, ii_c=0, iii=0, iii_c=0)
for n in [1, 5, 13, 17, 29, 65, 85]:
    for p in [q for q in range(5, 90) if pgood(q) and n % q]:
        m = (p - 1) // 4
        k = (p - 1) // 2
        for b in bs((n * p) ** 2)[:3]:
            piN = piof(b, n * p)
            pin = piof(b, n)
            pip = piof(b, p)
            s = 1 if piN[0] ** 2 - piN[1] ** 2 > 0 else -1
            r = (-b) % p
            delta = (-1) ** m * (1 if pow((1 + r) % p, (p - 1) // 2, p) == 1 else -1)

            def prod_sl(u):
                z = np.arange(1, k + 1) * u / complex(pip[0], -pip[1])  # a u / conj(pi_p)  (units of varpi)
                return np.exp(np.sum(np.log(sl(z).astype(complex))))

            u = 2 * s * (1 + 1j) * complex(*gmul(pin, pin)) * complex(*pip)
            lhs = prod_sl(u)
            Pbar = np.conj(Pprod(pip, p))
            st["i_tot"] += 1
            st["i"] += abs(lhs - delta * Pbar) < 1e-6
            st["i_c1"] += abs(lhs + delta * Pbar) < 1e-6
            u2 = 2 * s * (1 + 1j) * complex(*pin) * complex(*pip)
            st["i_c2"] += abs(prod_sl(u2) - delta * Pbar) < 1e-6
            # (ii)
            nu = s * (1 - 1j) * VARPI * complex(*gmul(piN, piN)) / np.pi
            lhs2 = nu**k
            th = TH3
            rhs2 = (-1j) ** m * complex(*piN) ** (p - 1) * th ** (p - 1)
            st["ii_tot"] += 1
            st["ii"] += abs(lhs2 - rhs2) < 1e-6 * abs(rhs2)
            st["ii_c"] += abs(lhs2 - (1j) ** m * complex(*piN) ** (p - 1) * th ** (p - 1)) < 1e-6 * abs(rhs2)
            # (iii)
            uu = complex(*piN) ** 2 * TH3**2 / nu
            z8 = np.exp(1j * np.pi / 4)
            st["iii"] += abs(abs(uu) - 1) < 1e-9 and any(abs(uu - s * z8**j) < 1e-9 for j in (1, -1, 3, -3))
            st["iii_c"] += abs(uu - s) < 1e-9
print(
    f"(i)  Gauss product: {st['i']} of {st['i_tot']}; control -delta: {st['i_c1']}; "
    f"control pi_n for pi_n^2: {st['i_c2']}"
)
print(f"(ii) nu^k = (-i)^m pi_N^(p-1) theta_3^(p-1): {st['ii']} of {st['ii_tot']}; control i^m: {st['ii_c']}")
print(f"(iii) u(E,omega_0) = s zeta_8^odd (a unit): {st['iii']} of {st['ii_tot']}; control u = s: {st['iii_c']}")
