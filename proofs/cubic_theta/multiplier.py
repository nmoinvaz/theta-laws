"""Step 3, the multiplier of η at γ = (α β; c d) with γω = z_R, for c > 0 and the principal root:
η(γω) = e^(πi [(α + d)/(12c) − s(d, c) − 1/4]) (cω + d)^(1/2) η(ω), with s the Dedekind sum. For c < 0 use −γ.
Control: s with the wrong sign."""

from fractions import Fraction as Fr
from base import eta_dk, isprime, mp, setup
from hexagon import mul

mp.mp.dps = 40
W_ = mp.e ** (2j * mp.pi / 3)


def cj(z):
    return (z[0] - z[1], -z[1])


def saw(x):
    x = x - (x.numerator // x.denominator)
    return Fr(0) if x == 0 else x - Fr(1, 2)


def ded(d, c):
    return sum(saw(Fr(k, c)) * saw(Fr(d * k, c)) for k in range(1, c))


cnt = dict(n=0, ok=0, ctl=0)
for p in [q for q in range(19, 260, 18) if isprime(q)]:
    S = setup(p)
    b = S["b"]
    pi1 = S["pi1"]
    pb2 = mul(cj(pi1), cj(pi1))
    x1 = mul((0, 1), mul((1, 2), pb2))
    c_, d_ = x1[1], x1[0]
    mu = mul((1, 1), mul((2, 0), mul((1, 2), mul(pi1, pi1))))
    nmu = mu[0] ** 2 - mu[0] * mu[1] + mu[1] ** 2
    x2n = mul((1 - b, 2), cj(mu))
    x2 = (x2n[0] // nmu, x2n[1] // nmu)
    al, be = x2[1], x2[0]
    a_, b_, cc, dd = al, be, c_, d_
    if cc < 0:
        a_, b_, cc, dd = -a_, -b_, -cc, -dd
    zR = (mp.mpf(-b) + mp.sqrt(3) * 1j) / (6 * p * p)
    vz = eta_dk(zR, 0)
    vw = eta_dk(W_, 0)
    sd = ded(dd, cc)
    ph = Fr(a_ + dd, 12 * cc) - sd - Fr(1, 4)
    pred = mp.e ** (1j * mp.pi * mp.mpf(ph.numerator) / ph.denominator) * mp.sqrt(cc * W_ + dd)
    predc = mp.e ** (-1j * mp.pi * mp.mpf(ph.numerator) / ph.denominator) * mp.sqrt(cc * W_ + dd)
    cnt["n"] += 1
    cnt["ok"] += abs(vz / (pred * vw) - 1) < 1e-15
    cnt["ctl"] += abs(vz / (predc * vw) - 1) < 1e-15
    e24 = mp.arg(vz / (mp.sqrt(cc * W_ + dd) * vw)) / (2 * mp.pi) * 24
    print(p, (a_, b_, cc, dd), "c w + d =", mp.nstr(cc * W_ + dd, 8), " eps = zeta_24^", mp.nstr(e24, 6), flush=True)
print(cnt)
