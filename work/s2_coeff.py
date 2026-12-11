"""Step 2 hypotheses (weights, characters, normalization).
(a) F_chi = sum chi(m) a(m) q^(m^2) == D^j F = sum m^(2j) a(m) q^(m^2) mod pi1-prime P (w -> w1), j=(p-1)/3; and F_chibar == D^j' F, j'=(p-1)/6.
    controls: chibar for chi.
(b) E_{2j,psi}, psi = chibar:  p*B_{k,psi} == -1 mod P  (so v(B)=-1), hence E~ == 1 mod p; psi(a) a^{2j} == 1 mod P.  control psi = chi.
    Same for E_{j,chi} (weight j = 2j').   Exact arithmetic in Q(w): B_{k,psi} = p^(k-1) sum_a psi(a) B_k(a/p)."""
import math
from fractions import Fraction as Fr
import cypari2
from base import *
pari = cypari2.Pari(); pari.allocatemem(10**9)

def ebar(p, a, w1):   # psi(a) = chibar(a) = w^(+e), chi(a) = w^(-e), m^((p-1)/3) = w1^e
    return chi_exp(a, p, w1)

res = dict(n=0, F1=0, F1c=0, F2=0, F2c=0, Bk=0, Bkc=0, Bk2=0, Bk2c=0, pw=0, pwc=0, qexp=0, qexpn=0)
for p in [q for q in range(19, 400, 18) if isprime(q)]:
    S = setup(p); w1 = S["w1"]
    j, jp = (p - 1) // 3, (p - 1) // 6
    res["n"] += 1
    ok1 = ok1c = ok2 = ok2c = True
    for m in range(1, 6 * p):
        e = chi_exp(m, p, w1) if m % p else None
        if e is None:
            continue
        chi_m = pow(w1, (-e) % 3, p)         # chi(m) -> w1^(-e)
        chib_m = pow(w1, e % 3, p)
        ok1 &= chi_m == pow(m, 2 * j, p)
        ok1c &= chib_m == pow(m, 2 * j, p)
        ok2 &= chib_m == pow(m, 2 * jp, p)
        ok2c &= chi_m == pow(m, 2 * jp, p)
    res["F1"] += ok1; res["F1c"] += ok1c; res["F2"] += ok2; res["F2c"] += ok2c
    # Eisenstein: (k, psi sign): line 1: k = 2j, psi = chibar ; line 2: k = j, psi = chi.  exps: psi=chibar -> w^(+e)
    for (k, sgn, key, keyc) in ((2 * j, +1, "Bk", "Bkc"), (j, -1, "Bk2", "Bk2c")):
        pol = pari(f"bernpol({k})")
        S_ = [Fr(0)] * 3
        for a in range(1, p):
            e = chi_exp(a, p, w1)
            val = pari.subst(pol, "x", pari(f"{a}/{p}"))
            S_[(sgn * e) % 3] += Fr(int(val.numerator()), int(val.denominator()))
        # psi(a) = w^(sgn*e) ; B = p^(k-1) (S0 + S1 w + S2 w^2) = p^(k-1) ((S0 - S2) + (S1 - S2) w)
        x, y = (S_[0] - S_[2]) * p ** (k - 1), (S_[1] - S_[2]) * p ** (k - 1)
        pB = (x * p, y * p)
        assert pB[0].denominator % p and pB[1].denominator % p
        val = (pB[0].numerator * pow(pB[0].denominator, -1, p) + pB[1].numerator * pow(pB[1].denominator, -1, p) * w1) % p
        res[key] += val == p - 1
        # control: the other character
        S2_ = [Fr(0)] * 3
        for a in range(1, p):
            e = chi_exp(a, p, w1)
            val2 = pari.subst(pol, "x", pari(f"{a}/{p}"))
            S2_[(-sgn * e) % 3] += Fr(int(val2.numerator()), int(val2.denominator()))
        xc, yc = (S2_[0] - S2_[2]) * p ** k, (S2_[1] - S2_[2]) * p ** k
        if xc.denominator % p == 0 or yc.denominator % p == 0:
            res[keyc] += 0
        else:
            vc = (xc.numerator * pow(xc.denominator, -1, p) + yc.numerator * pow(yc.denominator, -1, p) * w1) % p
            res[keyc] += vc == p - 1
    # psi(a) a^k == 1
    okp = okpc = True
    for a in range(1, p):
        e = chi_exp(a, p, w1)
        okp &= pow(w1, e % 3, p) * pow(a, 2 * j, p) % p == 1
        okpc &= pow(w1, (-e) % 3, p) * pow(a, 2 * j, p) % p == 1
    res["pw"] += okp; res["pwc"] += okpc
    print(p, flush=True)
print(res)
