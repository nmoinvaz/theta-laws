"""E_{p-1}(E, omega_0) with E: Y^2 = 4X^3 - 1, omega_0 = dX/Y, vs Hasse coefficient of x^(p-1) in (4x^3-1)^((p-1)/2), mod p."""
import cypari2
from math import comb
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
pari.set_real_precision(450)
from base import *
for p in [19, 37, 73, 109, 127]:
    V = pari(f"""my(k={p-1}, q=exp(2*Pi*I*(-1+sqrt(-3))/2), s=0, B=bernfrac(k)); 
      s=1-2*k/B*sum(n=1,200,sigma(n,k-1)*q^n);
      my(E6=1-504*sum(n=1,200,sigma(n,5)*q^n));
      real(s/E6^(k/6))""")   # = kappa_p (a rational)
    kap = pari.bestappr(V, 10**120)
    A_model = pari(f"{kap}*(-216)^({(p-1)//6})")
    # reduce mod p
    A_mod = int(pari(f"lift(Mod({A_model}, {p}))"))
    m = (p - 1) // 3
    A_H = (comb((p - 1) // 2, m) * pow(4, m, p) * (-1) ** ((p - 1) // 6)) % p
    print(p, "kappa has denominator coprime to p:", int(pari(f"denominator({kap})")) % p != 0, "A_model mod p", A_mod, "A_Hasse", A_H, A_mod == A_H)
