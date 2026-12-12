"""Step 4: E_{p−1}(E, ω_0) ≡ the Hasse invariant mod p, for E: Y² = 4X³ − 1, ω_0 = dX/Y (E6 = −216, E4 = 0).
E_{p−1}(E, ω_0) = κ_p (−216)^((p−1)/6) with κ_p = E_{p−1}(ω)/E6(ω)^((p−1)/6) rational. The Hasse invariant A is the
coefficient of x^(p−1) in (4x³ − 1)^((p−1)/2). And A ≡ (3/p) π̄_1 mod 𝔓, from a_p(y² = x³ − 16) = (3/p)(π_1 + π̄_1),
the twist by 3 of x³ + y³ = 1 (RVZ §2: ψ((α)) = α for α ≡ 1 mod 3).
Controls: A without the sign (−1)^((p−1)/6); A = π̄_1."""

import cypari2
from math import comb
from base import setup
from common import legendre

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(450)
res = dict(n=0, kap=0, kap_ctl=0, hasse_pi=0, pi_ctl=0)
for p in [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127]:
    V = pari(f"""my(k={p - 1}, q=exp(2*Pi*I*(-1+sqrt(-3))/2), B=bernfrac(k));
      s=1-2*k/B*sum(n=1,200,sigma(n,k-1)*q^n); my(E6=1-504*sum(n=1,200,sigma(n,5)*q^n)); real(s/E6^(k/6))""")
    kap = pari.bestappr(V, 10**120)
    Am = int(pari(f"lift(Mod({kap}*(-216)^({(p - 1) // 6}), {p}))"))
    m = (p - 1) // 3
    AH = comb((p - 1) // 2, m) * pow(4, m, p) * (-1) ** ((p - 1) // 6) % p
    AHc = comb((p - 1) // 2, m) * pow(4, m, p) % p
    res["n"] += 1
    res["kap"] += Am == AH
    res["kap_ctl"] += Am == AHc
    if p % 9 == 1 or p % 18 == 1 or True:
        S = setup(p) if p % 9 == 1 else None
        if S:
            c, d = S["pi1"]
            w1 = S["w1"]
            pib = ((c - d) - d * w1) % p
            res["hasse_pi"] += AH == legendre(3, p) * pib % p
            res["pi_ctl"] += AH == pib
print(res, "(hasse_pi/pi_ctl counted only at p = 1 mod 9: p = 19, 37, 73, 109, 127)")

# a_p of y^2 = x^3 - 16 (Q-isomorphic to Y^2 = 4X^3 - 1 via x = 4X, y = 4Y) against (3/p)(pi1 + pibar1) = (3/p)(2c - d)
r2 = dict(n=0, ap=0, ap_ctl=0, hasse=0)
for p in [19, 37, 73, 109, 127, 163, 181, 199, 271, 307, 379, 397]:
    S = setup(p)
    c, d = S["pi1"]
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    N = 1 + sum(sq[(x**3 - 16) % p] for x in range(p))
    ap = p + 1 - N
    m = (p - 1) // 3
    AH = comb((p - 1) // 2, m) * pow(4, m, p) * (-1) ** ((p - 1) // 6) % p
    r2["n"] += 1
    r2["ap"] += ap == legendre(3, p) * (2 * c - d)
    r2["ap_ctl"] += ap == (2 * c - d)
    r2["hasse"] += ap % p == AH
print("a_p(y^2=x^3-16) = (3/p)(pi1+pibar1):", r2)
