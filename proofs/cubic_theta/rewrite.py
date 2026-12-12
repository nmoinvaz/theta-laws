"""Step 1, numerically: the rewriting of Rosu's sum at the CM point as a twisted eta value at z_R, and
R_p = −χ(6)⁻¹ π̄_1 η_χ(z_R)/η(z_R), with Rosu's Lemma 6.4 checked in rosu64.py."""

import math
from base import OM, chi_exp, eta_twist, isprime, mp, setup
from cubic import theta_r

mp.mp.dps = 30
res = dict(n=0, a=0, ctl=0, b=0)
for p in [q for q in range(19, 260, 18) if isprime(q)]:
    S = setup(p)
    b = S["b"]
    w1 = S["w1"]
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
    pib = c + d * OM**2
    Rp = lhs / th0
    Rp2 = -(1 / chi6) * pib * e1 / eta_twist(zR, p, w1, 0)
    res["b"] += abs(Rp - complex(Rp2)) < 1e-9 * max(1, abs(Rp))
    print(p, abs(lhs), abs(lhs - complex(rhs)), abs(Rp - complex(Rp2)), flush=True)
print(res)
