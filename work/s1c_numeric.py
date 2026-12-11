"""Step 1c. Numerical check of the rewriting at the CM point (c1.py of the coordinator, extended) and of
R_p = -chi(6)^-1 pibar1 eta_chi(z_R)/eta(z_R) (with Rosu L6.4 checked in t_rosu64.py)."""
import math, cmath
from base import *
from cubic import theta_r
import numpy as np
mp.mp.dps = 30
res = dict(n=0, a=0, ctl=0, b=0)
for p in [q for q in range(19, 260, 18) if isprime(q)]:
    S = setup(p); b = S["b"]; w1 = S["w1"]
    tau = (-b + 1j * math.sqrt(3)) / 2
    lhs = 0
    for k in range(1, p):
        r = next(x for x in range(k, 6 * p, p) if x % 6 == 1)
        lhs += complex(OM ** (-chi_exp(k, p, w1))) * theta_r(p, r, b)
    zR = mp.mpmathify(tau) / (3 * p * p)
    e1 = eta_twist(zR, p, w1, 1)
    cp = -((-1) ** ((p - 1) // 6))
    chi6 = OM ** (-chi_exp(6, p, w1))
    rhs = cp * e1 / chi6
    res["n"] += 1
    res["a"] += abs(lhs - complex(rhs)) < 1e-9 * max(1, abs(lhs))
    res["ctl"] += abs(lhs + complex(rhs)) < 1e-9 * max(1, abs(lhs)) and abs(lhs) > 1e-6
    # R_p via theta_0 = eta(tau/3):  R_p = lhs/theta_0 ; = -chi(6)^-1 pibar1 eta_chi/eta(z_R)
    th0 = theta_r(p, 0, b)
    c, d = S["pi1"]
    pib = c + d * OM ** 2
    Rp = lhs / th0
    Rp2 = -(1 / chi6) * pib * e1 / eta_twist(zR, p, w1, 0)
    res["b"] += abs(Rp - complex(Rp2)) < 1e-9 * max(1, abs(Rp))
    print(p, abs(lhs), abs(lhs - complex(rhs)), abs(Rp - complex(Rp2)), flush=True)
print(res)
