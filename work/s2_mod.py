"""Step 2: modularity and nebentype, numerically (p = 19).
(M1) F = eta(24 t), F_chi = sum_{m>0} chi(m)(12/m) q^(m^2):  F_chi(g t)/F_chi(t) = chi(d)^s F(g t)/F(t) for g in Gamma_0(576 p^2); s determined (= +1 expected with chi = (./pibar1)_3 read as w^-e); control: chi(d)^(-s).
(M2) E~ = E_{k,psi}/const, psi = chibar, k = 2j:  E~(g t) = psi(d) (c t + d)^k E~(t) for g in Gamma_0(p); control: psi(d)^-1, and g outside Gamma_0(p).
Product F_chi * E~ then has trivial nebentype."""
import math
import cypari2
from base import *
mp.mp.dps = 30
pari = cypari2.Pari(); pari.allocatemem(10**9)
p = 19
S = setup(p); w1 = S["w1"]
j = (p - 1) // 3
Wc = mp.e ** (2j * mp.pi / 3)

def chi_val(m, sgn=1):          # chi(m) = w^(-e), conj w^(+e)
    if m % p == 0: return 0
    return Wc ** ((-sgn * chi_exp(m, p, w1)) % 3)

def F_and_Fchi(t):
    q = lambda m: mp.e ** (2j * mp.pi * m * m * t)
    mmax = int(math.sqrt(32 * 2.31 / (2 * math.pi * float(t.imag)))) + 5
    f = mp.mpc(0); fc = mp.mpc(0)
    for m in range(1, mmax):
        s = {1: 1, 5: -1, 7: -1, 11: 1}.get(m % 12, 0)   # (12/m)
        if s:
            qq = q(m)
            f += s * qq
            fc += s * chi_val(m) * qq
    return f, fc

res = dict(M1=0, M1n=0, M1c=0, M1m=0)
c = 576 * p * p
for d in [2, 5, 7, 11, 13, 17, 23, 29, 31]:
    if math.gcd(d, c) != 1 or chi_val(d) == 1:
        continue
    a = pow(d, -1, c); b = (a * d - 1) // c
    t0 = mp.mpc(-d, 0.5) / c                        # |c t0 + d| = 0.5
    t1 = (a * t0 + b) / (c * t0 + d)
    f0, fc0 = F_and_Fchi(t0)
    f1, fc1 = F_and_Fchi(t1)
    r = (fc1 / fc0) / (f1 / f0)
    res["M1n"] += 1
    res["M1"] += abs(r - chi_val(d)) < 1e-6
    res["M1c"] += abs(r - mp.conj(chi_val(d))) < 1e-6
    print("d", d, "ratio", mp.nstr(r, 10), "chi(d)", mp.nstr(chi_val(d), 10), flush=True)
print(res)

# (M2)
from fractions import Fraction as Fr
k = 2 * j
pol = pari(f"bernpol({k})")
Sx = [Fr(0)] * 3
for a_ in range(1, p):
    e = chi_exp(a_, p, w1)
    v = pari.subst(pol, "x", pari(f"{a_}/{p}"))
    Sx[e % 3] += Fr(int(v.numerator()), int(v.denominator()))      # psi = chibar = w^(+e)
X = (Sx[0] - Sx[2]) * p ** (k - 1); Y = (Sx[1] - Sx[2]) * p ** (k - 1)
Bpsi = mp.mpf(X.numerator) / X.denominator + mp.mpf(Y.numerator) / Y.denominator * Wc     # B_{k,psi}
a0 = -Bpsi / (2 * k)                                                                      # L(1-k,psi)/2
def psi(m): return 0 if m % p == 0 else Wc ** (chi_exp(m, p, w1) % 3)
N = 400
sg = [mp.mpc(0)] * (N + 1)
for dd in range(1, N + 1):
    w_ = psi(dd) * mp.mpf(dd) ** (k - 1)
    if w_ == 0: continue
    for n_ in range(dd, N + 1, dd):
        sg[n_] += w_
def Et(t):
    q = mp.e ** (2j * mp.pi * t)
    tot = a0; qn = mp.mpf(1)
    for n_ in range(1, N + 1):
        qn *= q
        tot += sg[n_] * qn
    return tot / a0
r2 = dict(n=0, ok=0, inv=0, out=0, outn=0)
for dd in [2, 3, 5, 7, 8]:
    if math.gcd(dd, p) != 1 or psi(dd) == 1: continue
    aa = pow(dd, -1, p); bb = (aa * dd - 1) // p
    t0 = mp.mpc(-dd, 0.9) / p
    t1 = (aa * t0 + bb) / (p * t0 + dd)
    ratio = Et(t1) / ((p * t0 + dd) ** k * Et(t0))
    r2["n"] += 1
    r2["ok"] += abs(ratio - psi(dd)) < 1e-12
    r2["inv"] += abs(ratio - mp.conj(psi(dd))) < 1e-12
    print("(M2) d", dd, mp.nstr(ratio, 10), mp.nstr(psi(dd), 10), flush=True)
# control: g outside Gamma_0(p): [[1,0],[1,1]]
t0 = mp.mpc(-1, 0.9); t1 = t0 / (t0 + 1)
r2["outn"] += 1
r2["out"] += abs(Et(t1) / ((t0 + 1) ** k * Et(t0)) - 1) < 1e-12
print(r2)
print("constant term a0 = L(1-k,psi)/2 =", mp.nstr(a0, 8), " (p*B_{k,psi} = ", mp.nstr(p * Bpsi, 8), ")")
