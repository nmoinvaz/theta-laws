"""Rosu Lemma 6.4 form: eta(z_R)/theta_0(tau) vs (-1)^((p-1)/6) pibar1 (and pi1); z_R = tau/(3p^2)."""
import math
from base import *
cnt = dict(n=0, pb=0, p1=0, ctl=0)
for p in [q for q in range(19, 400, 18) if isprime(q)]:
    S = setup(p)
    b = S["b"]
    tau = (-b + 1j * mp.sqrt(3)) / 2
    zR = tau / (3 * p * p)
    e_z = eta_twist(zR, p, S["w1"], 0)
    e_0 = eta_twist(tau / 3, p, S["w1"], 0)
    c, d = S["pi1"]
    pi1 = c + d * OM
    pib = mp.conj(pi1)
    r = e_z / e_0
    sgn = (-1) ** ((p - 1) // 6)
    cnt["n"] += 1
    cnt["pb"] += abs(r - sgn * pib) < 1e-20
    cnt["p1"] += abs(r - sgn * pi1) < 1e-20
    cnt["ctl"] += abs(r + sgn * pib) < 1e-20
    print(p, mp.nstr(r, 12), mp.nstr(sgn * pib, 12), flush=True)
print(cnt)
