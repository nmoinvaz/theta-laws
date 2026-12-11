"""Law 20: ring class twists of the Fermat cubic x³ + y³ = 1, by Rosu's theta and an odd theta, line by line.

    (20) L(F ⊗ φ, 1) = 2π·|θ_φ|²/(9·3^(1/4)·p)          if φ(w₁) = 1
         L(F ⊗ φ, 1) = π·|ϑ_φ|²/(c·p), φ odd,  c = 2·3^(3/4) if φ(w₁) = 1,  c = 3^(3/4) if φ(w₁) = ω
         ϑ_r + ω²·ϑ_{w₁r} + ω·ϑ_{w₁²r} = 0, so ϑ_φ = 0 if φ(w₁) = ω²;  L(F ⊗ φ, 1) = 0 if φ(w₁) = ω²

Here p ≡ 1 mod 3 is prime, π₁ = −(a + bω) the primary prime of norm p (a ≡ 2, b ≡ 0 mod 3), w₁ ≡ ω mod π₁, and
b′ is odd with b′ ≡ 0 mod 3 and b′ ≡ 2w₂ + 1 mod p², w₂ ≡ ω mod π₁², as in Rosu's sum of (13); τ_R = (−b′ + √−3)/2.
θ_r = Σ_n (−1)^n e^(πi(n + r/p − 1/6)²·τ_R) for r ≡ 1 mod 6 and ϑ_r = Σ_n (−1)^n e^(πi(n + r/p + 1/2)²·3τ_R) for r
odd; θ_φ = Σ_{k mod p} φ(k)·θ_{r(k)} and ϑ_φ the same, r(k) ≡ k mod p. F: x³ + y³ = 1, conductor 27, and
L(F ⊗ φ, s) = Σ β·φ(β/β̄ mod π₁)·Nβ^(−s) over β ≡ 1 mod 3 prime to p. For cubic φ, p ≡ 1 mod 9, the first line is
Rosu's formula behind (13). By L(E ⊗ φ, s) = (1 + 2·4^(−s))·L(F ⊗ φ, s) at φ(w) = ω², with q = π̄₁, the second line
gives (19) at its odd φ with φ(w) = ω²: L(E ⊗ φ, 1) = 3^(1/4)·π·|ϑ_φ|²/(2p).

The reduction, with lines λ of Z[ω]/p, u = λ̄/λ mod π̄₁ and 𝔟_λ = Zλ + pZ[ω] as in (19):

    Hecke    L(F ⊗ φ, 1) = Σ_λ φ(u)·F(𝔟_λ), F(𝔟) = Σ_{β ∈ 𝔟, β ≡ 1 mod 3} 1/β̄
    split    G_a(𝔟) = Σ_{β ∈ 𝔟, 3 ∤ β} ζ_β^a/β̄ with ζ_β the sixth root of unity ≡ β mod 3; F = (G_1 + G_3 + G_5)/6,
             G_a(ω𝔟) = ω^(a+1)·G_a(𝔟), and G_1(𝔟_λ) = 0 at every line
    lines    Σ_{k mod p} θ_{uk}·conj θ_k = (3^(5/4)·p/(4π))·G_5(𝔟_λ)
             Σ_{k mod p} ϑ_{uk}·conj ϑ_k = (p/(4π·3^(1/4)))·[(G_3 + 2G_5)(𝔟_λ) − (G_3 + 2G_5)(𝔟_λ′)], u(λ′) = −u(λ)

Controls: φ̄ for φ in the thetas; −u for u in the per-line identities; ω and ω² swapped in the three-term relation.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/fermat.py [--lmax 62] [--smax 80]
"""

import argparse
import cmath
import math

import cypari2

import numpy as np

from common import isprime
from cubic import theta_r
from hexagon import primary
from ringclass import base, characters, eis, hecke, kind, lines

S3 = math.sqrt(3)
OM = cmath.exp(2j * math.pi / 3)
ZETA = {}                                                   # sixth roots of unity by residue mod 3
for j, (x, y) in enumerate([(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]):
    ZETA[x % 3, y % 3] = cmath.exp(1j * math.pi * j / 3)


def point(p):
    """b′ and w₁ ≡ ω mod π₁"""
    a, b = primary(p)
    c, d = -a, -b
    s, t = c * c - d * d, 2 * c * d - d * d                  # π₁² = s + tω
    w2 = (-s * pow(t, -1, p * p)) % (p * p)
    b0 = (2 * w2 + 1) % (p * p)
    return next(x for x in range(b0, b0 + 6 * p * p + 1, p * p) if x % 2 and x % 3 == 0), (-c * pow(d, -1, p)) % p


def odd_theta(p, r, b):
    """ϑ_r = Σ_n (−1)^n e^(πi(n + r/p + 1/2)²·3τ_R), with exact phases"""
    n0 = -(r // p)
    n = np.arange(n0 - 12, n0 + 13)
    m = 2 * p * n + 2 * r + p
    ph = (-3 * b * m * m) % (16 * p * p)
    return np.sum((-1.0) ** n * np.exp(1j * np.pi * ph / (8 * p * p) - np.pi * 3 * S3 * m * m / (8 * p * p)))


def thetas(p, b):
    """θ_{r(k)} and ϑ_{r(k)} for k mod p"""
    th = np.array([theta_r(p, next(x for x in range(k, 7 * p, p) if x % 6 == 1), b) for k in range(p)])
    va = np.array([odd_theta(p, next(x for x in range(k, 3 * p, p) if x % 2), b) for k in range(p)])
    return th, va


def coefficients(p, ch, w1, top):
    """a_n of L(F ⊗ φ)"""
    a = np.zeros(top + 1)
    lim = math.isqrt(4 * top // 3) + 2
    for x in range(-lim, lim + 1):
        for y in range(-lim, lim + 1):
            n = x * x - x * y + y * y
            if 0 < n <= top and n % p and x % 3 == 1 and y % 3 == 0:
                u = (x + y * w1) * pow(x + y * w1 * w1, -1, p) % p
                a[n] += (complex(x - y / 2, y * S3 / 2) * ch[u]).real
    return a


def split(p, a):
    """G_a(𝔟_λ) at each line, keyed by u = λ̄/λ mod q, by Hecke's expansion"""
    out = {}
    for u, x, z, _, s in lines(p):
        c = np.zeros((3, 3), complex)
        for j in range(3):
            for k in range(3):
                re, im = (j - k * p, k * p) if x is None else (p * j + k * x, k)
                if (re % 3, im % 3) in ZETA:
                    c[j, k] = ZETA[re % 3, im % 3] ** (-a)
        out[u] = hecke(c, 3, z).conjugate() / s
    return out


def sign(p, ch, w1, kd):
    """Hecke's sign −i·(γ/|γ|)·τ(ε)/√N𝔣, ε(x) = ζ̄_x·φ(ζ̄_x² mod π₁)·φ(x/x̄ mod π₁), 𝔣 = √−3·p or 3p, γ = −3p or 3√−3·p"""
    g = 3 * p
    a, b = (v.ravel() for v in np.meshgrid(np.arange(g), np.arange(g)))
    s, t = (a + b * w1) % p, (a + b * w1 * w1) % p
    ok = (s > 0) & (t > 0) & ((a + b) % 3 > 0)
    a, b, s, t = a[ok], b[ok], s[ok], t[ok]
    unit = np.zeros((3, 3), complex)                        # ζ̄·φ(ζ̄² mod π₁) at the unit ζ ≡ x mod 3
    for za, zb in ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)):
        unit[za % 3, zb % 3] = complex(za - zb / 2, -zb * S3 / 2) * ch[(za + zb * w1 * w1) ** 2 % p]
    eps = ch[s * np.array([0] + [pow(v, -1, p) for v in range(1, p)])[t] % p] * unit[a % 3, b % 3]
    if kd == 1:
        return 1j * np.sum(eps * np.exp(-2j * np.pi * (2 * a - b) / g)) / 3 / math.sqrt(3 * p * p)
    return np.sum(eps * np.exp(2j * np.pi * b / g)) / (3 * p)


def lfun(pari, a, level, sign):
    """PARI's L-function of the a_n, weight 2"""
    return pari.lfuncreate([pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]"), 0, [0, 1], 2, level, sign])


def cubic(pari, top):
    """the cubic φ against x³ + y³ = p and p², in the a_n prime to 3p up to 400 and in L(1)"""
    c = dict(n=0, an=0, l1=0)
    for p in (p for p in range(7, top, 6) if isprime(p)):
        _, w1 = point(p)
        curves = [pari.ellinit(pari.ellfromeqn(f"x^3+y^3-{m}")) for m in (p, p * p)]
        ans = [[int(v) for v in pari.ellan(e, 400)] for e in curves]
        for ch in characters(p):
            if np.abs(ch[1:] ** 3 - 1).max() > 1e-9:
                continue
            a = np.rint(coefficients(p, ch, w1, 400)[1:]).astype(int)
            hit = [j for j in (0, 1) if all(a[n - 1] == ans[j][n - 1] for n in range(1, 401) if math.gcd(n, 3 * p) < 2)]
            c["n"] += 1
            c["an"] += len(hit) == 1
            if len(hit) == 1 and abs(ch[w1] - 1) < 1e-9:
                ld = lfun(pari, coefficients(p, ch, w1, 120 * p), 27 * p * p, 1)
                c["l1"] += abs(float(pari.real(pari.lfun(ld, 1))) - float(pari.ellL1(curves[hit[0]]))) < 1e-8
    return c


def law20(pari, top):
    """(20) against PARI, with the Hecke step, and (19) at its odd φ with φ(w) = ω²"""
    c = dict(n=0, ok=0, ctl=0, cplx=0, feq=-99, hecke=0, kinds=[0, 0, 0], odd=[0, 0], odd_ok=[0, 0], odd_ctl=[0, 0],
             zero=0, zero_n=0, e19=0, e19_n=0, sg=0, wrong=0)
    cr, co = 2 * math.pi / (9 * 3 ** 0.25), [math.pi / (2 * 3 ** 0.75), math.pi / 3 ** 0.75]
    for p in (p for p in range(7, top, 6) if isprime(p)):
        b, w1 = point(p)
        _, w = base(p)
        th, va = thetas(p, b)
        fq = {u: v for u, v in zip(*split_sum(p))}
        e = eis(p)
        for ch in characters(p):
            kd, par = kind(ch[w1]), 1 if ch[p - 1].real > 0 else -1
            sg = 1 if kd == 0 else -1 if kd == 2 else -par
            level = (9 if kd == 1 else 27) * p * p
            a = coefficients(p, ch, w1, int(20 * math.sqrt(level)))
            ld = lfun(pari, a, level, sg)
            c["feq"] = max(c["feq"], float(pari.lfuncheckfeq(ld)))
            c["sg"] += abs(sign(p, ch, w1, kd) - sg) < 1e-9
            c["wrong"] += float(pari.lfuncheckfeq(lfun(pari, a, level, -sg))) < -10
            lv = float(pari.real(pari.lfun(ld, 1)))
            cq = ch if w != w1 else ch.conjugate()          # the same character, keyed mod q
            c["hecke"] += abs(sum(cq[u] * v for u, v in fq.items()) - lv) < 1e-9 * max(1, lv)
            c["kinds"][kd] += 1
            if kd == 0:
                c["n"] += 1
                c["ok"] += abs(lv - cr * abs(np.sum(ch * th)) ** 2 / p) < 1e-8 * max(1, lv)
                if np.abs(ch.imag).max() > 1e-9:
                    c["cplx"] += 1
                    c["ctl"] += abs(lv - cr * abs(np.sum(ch.conjugate() * th)) ** 2 / p) < 1e-8 * max(1, lv)
            if par < 0 and kd < 2:
                v = co[kd] * abs(np.sum(ch * va)) ** 2 / p
                vc = co[kd] * abs(np.sum(ch.conjugate() * va)) ** 2 / p
                c["odd"][kd] += 1
                c["odd_ok"][kd] += abs(lv - v) < 1e-8 * max(1, lv)
                c["odd_ctl"][kd] += abs(lv - vc) < 1e-8 * max(1, lv) and abs(v - vc) > 1e-8
            if kd == 2 or (kd == 1 and par > 0):
                c["zero_n"] += 1
                c["zero"] += abs(lv) < 1e-12
            if kd == 1 and par < 0:                             # (19) with q = π̄₁: φ(w) = φ(w₁)² = ω²
                c["e19_n"] += 1
                l19 = sum(cq[u] * v for u, v in e.items()).real
                c["e19"] += abs(l19 - 3 ** 0.25 * math.pi * abs(np.sum(ch * va)) ** 2 / (2 * p)) < 1e-8 * max(1, l19)
    return c


def split_sum(p):
    """F(𝔟_λ) = (G_1 + G_3 + G_5)/6 at each line, as (keys, values)"""
    g = [split(p, a) for a in (1, 3, 5)]
    us = sorted(g[0])
    return us, [sum(x[u] for x in g) / 6 for u in us]


def steps(top):
    """the per-line identities, G_1 = 0, and the three-term relation"""
    c = dict(p=0, n=0, r=0, g1=0, x=0, x_ctl=0, y=0, y_ctl=0, rel=0, rel_ctl=0)
    for p in (p for p in range(7, top, 6) if isprime(p)):
        b, w1 = point(p)
        _, w = base(p)
        th, va = thetas(p, b)
        g1, g3, g5 = (split(p, a) for a in (1, 3, 5))
        e = 1 if w != w1 else -1                              # u keyed mod q = π̄₁ or q = π₁
        c["p"] += 1
        top5 = max(abs(v) for v in g5.values())
        for u in g1:
            c["n"] += 1

            def pair(t, v):
                return np.sum(t[pow(v, e, p) * np.arange(p) % p] * t.conjugate())

            def close(x, y):
                return abs(x - y) < 1e-8 * max(abs(x), abs(y), 1)

            h = g3[u] + 2 * g5[u] - g3[-u % p] - 2 * g5[-u % p]
            c["g1"] += abs(g1[u]) < 1e-12 * top5
            c["x"] += close(pair(th, u), 3 ** 1.25 * p / (4 * math.pi) * g5[u])
            c["x_ctl"] += close(pair(th, -u % p), 3 ** 1.25 * p / (4 * math.pi) * g5[u])
            c["y"] += close(pair(va, u), p / (4 * math.pi * 3 ** 0.25) * h)
            c["y_ctl"] += close(pair(va, -u % p), p / (4 * math.pi * 3 ** 0.25) * h)
        for r in range(1, p):
            c["r"] += 1
            c["rel"] += abs(va[r] + OM * OM * va[w1 * r % p] + OM * va[w1 * w1 * r % p]) < 1e-9 * abs(va).max()
            c["rel_ctl"] += abs(va[r] + OM * va[w1 * r % p] + OM * OM * va[w1 * w1 * r % p]) < 1e-9 * abs(va).max()
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lmax", type=int, default=62)
    ap.add_argument("--smax", type=int, default=80)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(30)
    c = law20(pari, args.lmax)
    print(f"(20) primes p ≡ 1 mod 3 below {args.lmax}, φ(w₁) = 1, ω, ω² at {c['kinds'][0]}, {c['kinds'][1]}, "
          f"{c['kinds'][2]} characters: worst functional equation 1e{c['feq']:.0f}; Hecke step at "
          f"{c['hecke']} of {sum(c['kinds'])}; Hecke's sign −i·(γ/|γ|)·τ(ε)/√N𝔣 = the sign at {c['sg']}, the "
          f"opposite sign (control) passing the functional equation at {c['wrong']}")
    print(f"(20) θ_φ at φ(w₁) = 1: {c['ok']} of {c['n']}, with θ_φ̄ (control) at {c['ctl']} of the {c['cplx']} "
          f"non-real φ")
    print(f"(20) ϑ_φ at odd φ: φ(w₁) = 1 at {c['odd_ok'][0]} of {c['odd'][0]}, φ(w₁) = ω at {c['odd_ok'][1]} of "
          f"{c['odd'][1]}, with ϑ_φ̄ (control, where it differs) at {c['odd_ctl'][0]} and {c['odd_ctl'][1]}; "
          f"L = 0 at {c['zero']} of the {c['zero_n']} φ with φ(w₁) = ω², or φ(w₁) = ω and φ even")
    print(f"(19) at odd φ with φ(w) = ω², by ϑ_φ with q = π̄₁: {c['e19']} of {c['e19_n']}")
    c = cubic(pari, args.lmax)
    print(f"(20) cubic φ: L(F ⊗ φ) matches one of x³ + y³ = p, p² in a_n prime to 3p, n ≤ 400, at {c['an']} of "
          f"{c['n']}, and in L(1) at {c['l1']} of those with φ(w₁) = 1")
    c = steps(args.smax)
    print(f"(20) proof steps at the {c['n']} lines of the {c['p']} primes p ≡ 1 mod 3 below {args.smax}: G_1 = 0 at "
          f"{c['g1']}; θ per line at {c['x']}, with −u (control) at {c['x_ctl']}; ϑ per line at {c['y']}, with −u "
          f"(control) at {c['y_ctl']}; three-term relation at {c['rel']} of {c['r']} r, with ω and ω² swapped "
          f"(control) at {c['rel_ctl']}")


if __name__ == "__main__":
    main()
