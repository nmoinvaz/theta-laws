"""Step 2 inputs, as q-expansions (exact rationals, T terms).
 f_1 = Theta * theta_np * Etilde,  Etilde = E_{k,chi_p}, k = (p-1)/2, chi_p = (./p)   weight 1+2m+... see below
 F   = Theta * nabla^m theta_n,   nabla_w f = E_{p-1} (D f - (w/12) E_2 f) + (w/12) E_{p+1} f   (weight w -> w+p+1)
 G   = Theta * D^m theta_n   (quasimodular, weight 1+2m)
Checks mod p (coefficientwise, all p-integral):
 (a) Etilde = 1 mod p, E_{p-1} = 1, E_{p+1} = E_2 mod p         (b) theta_np = D^m theta_n mod p
 (c) f_1 E_{p-1}^m = F mod p  (weights 1+2m+m(p-1) = 1+m(p+1) = weight F)     (d) F = G mod p
 (e) all coefficients of f_1, F, G, E_* have denominators prime to p
Controls: nabla with E_{p+1} -> E_{p-1} (wrong Kummer partner); theta_np = D^(m+1) theta_n; Etilde of weight k+2 wrong
(E_{k+2,chi} not = 1)."""

from fractions import Fraction as Fr
from base import jacobi
import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)
T = 90


def bern(k):
    x = pari.bernfrac(k)
    return Fr(int(x.numerator()), int(x.denominator()))


def sigma(k, j):
    return sum(d**k for d in range(1, j + 1) if j % d == 0)


def eis(k):
    c = -Fr(2 * k) / bern(k)
    return [Fr(1)] + [c * sigma(k - 1, j) for j in range(1, T)]


def eis_chi(k, p, extra=0):
    """E_{k,chi} with constant term 1: 1 + c sum_j (sum_{d|j} chi(d) d^(k-1)) q^j, c = -2k/B_{k,chi}, chi = (./p);
    B_{k,chi} = p^(k-1) sum_a chi(a) B_k(a/p)"""
    x = pari.bernpol(k)
    Bk = sum(jacobi(a, p) * Fr(str(pari.subst(x, "x", pari(a) / p))) for a in range(1, p)) * Fr(p) ** (k - 1)
    c = -Fr(2 * k) / Bk
    return [Fr(1)] + [c * sum(jacobi(d, p) * d ** (k - 1) for d in range(1, j + 1) if j % d == 0) for j in range(1, T)]


def mul(a, b):
    out = [Fr(0)] * T
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j in range(T - i):
            if b[j] != 0:
                out[i + j] += x * b[j]
    return out


def add(a, b, s=1):
    return [x + s * y for x, y in zip(a, b)]


def scal(a, c):
    return [c * x for x in a]


def D(a):
    return [j * x for j, x in enumerate(a)]


def theta_tw(n):
    a = [Fr(0)] * T
    a[0] = Fr(1) if n == 1 else Fr(0)
    for k in range(1, int(T**0.5) + 2):
        if k * k < T:
            a[k * k] += 2 * jacobi(k, n)
    return a


def modp(a, p):
    """coefficients mod p, None if some denominator is divisible by p"""
    out = []
    for x in a:
        if x.denominator % p == 0:
            return None
        out.append(x.numerator * pow(x.denominator, -1, p) % p)
    return out


res = dict(a=0, b=0, b_c=0, c=0, c_c=0, d=0, d_c=0, e=0, tot=0, eis_c=0, wt=0)
for p in [5, 13, 17, 29]:
    m = (p - 1) // 4
    k = (p - 1) // 2
    Ep1, Epp, E2 = eis(p - 1), eis(p + 1), [Fr(1)] + [-24 * sigma(1, j) for j in range(1, T)]
    Ek = eis_chi(k, p)
    Ek2 = eis_chi(k + 2, p)
    Theta = theta_tw(1)
    for n in [1, 5, 13, 17, 65]:
        if n % p == 0:
            continue
        res["tot"] += 1
        tn, tnp = theta_tw(n), theta_tw(n * p)
        a_ok = (
            all(
                v == 1 if i == 0 else v == 0
                for i, v in enumerate(modp(add(Ek, [Fr(1)] + [Fr(0)] * (T - 1), -1), p) or [1])
            )
            if False
            else None
        )
        ok_a = (
            modp(add(Ek, [Fr(1)] + [Fr(0)] * (T - 1), -1), p) == [0] * T
            and modp(add(Ep1, [Fr(1)] + [Fr(0)] * (T - 1), -1), p) == [0] * T
            and modp(add(Epp, E2, -1), p) == [0] * T
        )
        res["a"] += ok_a
        res["eis_c"] += modp(add(Ek2, [Fr(1)] + [Fr(0)] * (T - 1), -1), p) == [0] * T
        Dm = tn
        for _ in range(m):
            Dm = D(Dm)
        res["b"] += modp(add(tnp, Dm, -1), p) == [0] * T
        res["b_c"] += modp(add(tnp, D(Dm), -1), p) == [0] * T
        # nabla^m
        f, fc, w = tn, tn, Fr(1, 2)
        for j in range(m):
            f = add(mul(Ep1, add(D(f), scal(mul(E2, f), w / 12), -1)), scal(mul(Epp, f), w / 12))
            fc = add(
                mul(Ep1, add(D(fc), scal(mul(E2, fc), w / 12), -1)), scal(mul(Ep1, fc), w / 12)
            )  # control: E_{p-1} for E_{p+1}
            w += p + 1
        F, Fc, G = mul(Theta, f), mul(Theta, fc), mul(Theta, Dm)
        f1 = mul(mul(Theta, tnp), Ek)
        Em = [Fr(1)] + [Fr(0)] * (T - 1)
        for _ in range(m):
            Em = mul(Em, Ep1)
        f1Em = mul(f1, Em)
        res["c"] += modp(add(f1Em, F, -1), p) == [0] * T
        res["c_c"] += modp(add(f1Em, Fc, -1), p) == [0] * T
        res["d"] += modp(add(F, G, -1), p) == [0] * T
        res["d_c"] += modp(add(Fc, G, -1), p) == [0] * T
        res["e"] += all(x is not None for x in (modp(F, p), modp(f1, p), modp(G, p), modp(Ek, p)))
        res["wt"] += (
            (1 + 2 * m + m * (p - 1))
            == 1 + m * (p + 1)
            == (1 + sum(1 for _ in [0]) * 0 + 1 / 2 * 0 + (1 / 2 + m * (p + 1)) - 1 / 2)
        )
    print("p", p, "done", flush=True)
t = res["tot"]
print(f"(n,p) pairs: {t}")
print(f"(a) Etilde = E_(p-1) = 1, E_(p+1) = E_2 mod p: {res['a']}; control E_(k+2,chi) = 1: {res['eis_c']}")
print(f"(b) theta_np = D^m theta_n mod p: {res['b']}; control D^(m+1): {res['b_c']}")
print(f"(c) f_1 E_(p-1)^m = Theta nabla^m theta_n mod p: {res['c']}; control E_(p+1)->E_(p-1): {res['c_c']}")
print(f"(d) Theta nabla^m theta_n = Theta D^m theta_n mod p: {res['d']}; control: {res['d_c']}")
print(f"(e) p-integral coefficients of f_1, F, G, Etilde: {res['e']};  weight 1+2m+m(p-1) = 1+m(p+1): {res['wt']}")
