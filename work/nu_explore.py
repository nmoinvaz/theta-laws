"""Draft: f(nu) = [(nu, z0)_{F_P} = -1] for nu = xi + u*rho, xi = u^2 + v^2 in L_w = Q_2(cbrt 2).

Notes: unified formula b_2 = [(alpha, z0)_{F_P} = -1], N_{F_P/L_w}(z0) = -d exactly; checked in b2_explore.py at d = 19, k = 1
(B2: constant 0 at 10 of 10 bases).
"""

import itertools
import random
from collections import Counter

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)
pol = pari("t^3 - 2")
nf = pari.nfinit(pol)
w = pari.idealprimedec(nf, 2)[0]
t = pari.Mod(pari("t"), pol)
rng = random.Random(3)


def val(x):
    return int(pari.nfeltval(nf, pari.lift(x), w))


def rnd(B=6):
    while True:
        x = sum(rng.randint(-B, B) * t ** i for i in range(3))
        if x != 0:
            return x


def issq(x):
    return int(pari.nfislocalpower(nf, w, pari.lift(x), 2))


def knorm_ok(x):
    n = int(pari.norm(x))
    return int(pari.hilbert(n, -1, 2)) == 1 and int(pari.hilbert(n, 2, 2)) == 1 and int(pari.hilbert(n, 5, 2)) == 1


# nonzero classes of ker N among units: sample
classes = {}
tests = [t, -1 + 0 * t, 1 + t, 1 + t ** 2, 3 + 0 * t, 5 + 0 * t, 1 + 2 * t, 1 + t + t ** 2, 1 + 2 * t ** 2, 3 + t, -1 + t, 1 - t]
for a, b, c in itertools.product(range(-6, 7), repeat=3):
    x = a + b * t + c * t ** 2
    if x == 0 or val(x) != 0 or not knorm_ok(x):
        continue
    key = tuple(int(pari.nfhilbert(nf, x, y, w) == -1) for y in tests)
    classes.setdefault(key, x)
print("unit classes in ker N:", len(classes))


def run(xi, z0tries=200000):
    """F = L(rho), rho^2 = xi; z0 with N z0 = -3 (class 5 mod 8) up to w^prec"""
    P = pari.rnfinit(nf, pari(f"x^2 - ({xi})"))
    eq = pari.rnfequation(nf, pari(f"x^2 - ({xi})"), 1)
    F = pari.nfinit(eq[0])
    prs = pari.idealprimedec(F, 2)
    assert len(prs) == 1 and int(prs[0][2]) == 6
    P0 = prs[0]
    rho = pari.rnfeltreltoabs(P, pari("Mod(x, x^2 - (%s))" % xi))

    def elt(a, b):
        return pari.rnfeltreltoabs(P, pari("Mod((%s) + (%s)*x, x^2 - (%s))" % (a, b, xi)))

    z0 = None
    for _ in range(z0tries):
        a, b, tt = rnd(), rnd(), rnd()
        nm = pari.lift(a * a - xi * b * b + 3 * tt * tt)
        if nm != 0 and val(nm) - 2 * val(tt) >= 10:
            ti = pari.lift(1 / tt)
            z0 = elt(pari.lift(a * ti), pari.lift(b * ti))
            break
    assert z0 is not None

    def f(x):
        return int(pari.nfhilbert(F, x, z0, P0) == -1)

    return F, P0, elt, f


for key, xi in list(classes.items()):
    if not any(key):
        continue
    xi = pari.lift(xi)
    xi = pari.Mod(xi, pol)
    F, P0, elt, f = run(pari.lift(xi))
    res = Counter()
    for _ in range(20000):
        u = rnd(4) * rng.choice([1, 2, 4, 1, 2])
        if u == 0 or val(u) < 0:
            continue
        s = xi - u * u
        if s == 0:
            continue
        if val(s) % 2 or not issq(s * 1):
            continue
        res[(val(u) > 0, f(elt(pari.lift(xi), pari.lift(u))))] += 1
        # also swapped role: v as "u"
    print("xi", xi, "class", key, "(u nonunit?, f(nu)):", dict(res))


print("--- conductor of f on U^(n) for class 3")
key3 = [k for k in classes if k == (0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1)][0]
xi = pari.Mod(pari.lift(classes[key3]), pol)
F, P0, elt, f = run(pari.lift(xi))
# elements of 1+P^n in F: 1 + Pi^n * (random small combination); Pi uniformizer of F
Pi = None
vs = Counter()
for _ in range(5000):
    x = elt(pari.lift(rnd(3)), pari.lift(rnd(3))) / elt(pari.lift(t ** rng.choice([0, 1, 2, 3])), 0)
    vs[int(pari.nfeltval(F, x, P0)) if x != 0 else -99] += 1
    if x != 0 and int(pari.nfeltval(F, x, P0)) == 1:
        Pi = x
        break
print("vals", dict(vs))
print("uniformizer found", Pi)
assert Pi is not None
cnt = {}
for n in range(1, 15):
    bad = 0
    for _ in range(300):
        y = elt(pari.lift(rnd(3)), pari.lift(rnd(3))) / elt(pari.lift(t ** rng.choice([0, 1, 2, 3])), 0)
        if int(pari.nfeltval(F, y, P0)) < 0: continue
        z = 1 + pari.nfeltpow(F, Pi, n) * y
        if int(pari.nfeltval(F, z - 1, P0)) < n: continue
        bad += f(z)
    cnt[n] = bad
print("number of nontrivial f values on 1+Pi^n*y, 300 samples:", cnt)
