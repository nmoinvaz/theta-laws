"""Is E~_{k,psi}(E,w0,P)^3 an element of K = Q(w) ?  p=19.  E~ = E_{k,psi}/a0, normalized value (2 pi i/(lambda x1))^k E~(z_R)."""
import math, sys
import cypari2
from fractions import Fraction as Fr
from base import *
mp.mp.dps = 40
pari = cypari2.Pari(); pari.allocatemem(10**9)
pari.set_real_precision(40)
p = int(sys.argv[1]) if len(sys.argv) > 1 else 19
which = sys.argv[2] if len(sys.argv) > 2 else "chi"       # "chibar": k=2j, psi=chibar ; "chi": k=j, psi=chi
S = setup(p); w1 = S["w1"]; b = S["b"]
j = (p - 1) // 3
k, sgn = (2 * j, +1) if which == "chibar" else (j, -1)
W_ = mp.e ** (2j * mp.pi / 3)
pol = pari(f"bernpol({k})")
Sx = [Fr(0)] * 3
for a_ in range(1, p):
    e = chi_exp(a_, p, w1)
    v = pari.subst(pol, "x", pari(f"{a_}/{p}"))
    Sx[(sgn * e) % 3] += Fr(int(v.numerator()), int(v.denominator()))
X = (Sx[0] - Sx[2]) * p ** (k - 1); Y = (Sx[1] - Sx[2]) * p ** (k - 1)
Bpsi = mp.mpf(X.numerator) / X.denominator + mp.mpf(Y.numerator) / Y.denominator * W_
a0 = -Bpsi / (2 * k)
def psi(m): return 0 if m % p == 0 else W_ ** ((sgn * chi_exp(m, p, w1)) % 3)
zR = (mp.mpf(-b) + mp.sqrt(3) * 1j) / (6 * p * p)
q = mp.e ** (2j * mp.pi * zR)
N = int(40 * 2.31 / (2 * math.pi * float(zR.imag))) + 50
print("N terms", N, flush=True)
import numpy as np
# sigma_{k-1,psi}(n) as exact complex via residues of psi exponents: psi(d) = w^(e(d)) -> accumulate 3 integer arrays
e_arr = np.array([-1] + [chi_exp(d, p, w1) if d % p else -1 for d in range(1, p)])
acc = [np.zeros(N + 1, dtype=object) for _ in range(3)]
for d in range(1, N + 1):
    if d % p == 0: continue
    e = int(e_arr[d % p]); e = (sgn * e) % 3
    dk = d ** (k - 1)
    for n in range(d, N + 1, d):
        acc[e][n] += dk
tot = a0; qn = mp.mpf(1)
for n in range(1, N + 1):
    qn *= q
    s = acc[0][n] + acc[1][n] * W_ + acc[2][n] * W_ ** 2
    tot += s * qn
Et = tot / a0
# normalization: value on (E, w0): (2 pi i/(lambda x1))^k * Et ; lambda^6 = g3
qw = mp.e ** (2j * mp.pi * W_)
def sig(n, kk): return sum(d ** kk for d in range(1, n + 1) if n % d == 0)
E6w = 1 - 504 * sum(sig(n, 5) * qw ** n for n in range(1, 120))
lam = ((2 * mp.pi) ** 6 * E6w / 216).real ** (mp.mpf(1) / 6)
c, d = S["pi1"]
# x1 = w sqrt-3 pibar1^2
from hexagon import mul
def cj(z): return (z[0] - z[1], -z[1])
x1p = mul((0, 1), mul((1, 2), mul(cj((c, d)), cj((c, d)))))
x1 = x1p[0] + x1p[1] * W_
val = (2j * mp.pi / (lam * x1)) ** k * Et
cube = val ** 3
y = 2 * cube.imag / mp.sqrt(3); x = cube.real + y / 2
print("value", mp.nstr(val, 15), "cube", mp.nstr(cube, 20))
print("x,y:", mp.nstr(x, 25), mp.nstr(y, 25))
for nm, v in (("x", x), ("y", y)):
    print(nm, pari.bestappr(pari(str(v)), 10**12))
print("--- rational reconstruction test with error")
for nm, v in (("x", x), ("y", y)):
    for bound in (10**8, 10**14, 10**20):
        r = pari.bestappr(pari(str(v)), bound)
        err = abs(mp.mpf(int(r.numerator())) / int(r.denominator()) - v)
        print(nm, bound, r, mp.nstr(err, 3))
