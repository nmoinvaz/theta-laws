"""The L lines of (159), (163), (164), (165) and (168), at every j and every character, step by step.

Setting of sqrt2lines.py. For j = 2r + δ, ϑ^(j) is ∂^r of a theta of weight κ = 1/2 + δ, ∂ the Maass derivative in
w = 2τ: Σ φ(k)·k^δ·e(k²w/2) at odd b ("all k"), or Σ_{k odd} (−4/k)·φ(k)·k^δ·e(k²w/8) ("odd k"). With
T^(j)_u = Σ_{k ≡ ul} P(k)·P(l)·e(k²τ − l²τ̄) for the weights P of ∂^r, |ϑ^(j)_φ|² = Σ_u φ(u)·T^(j)_u.
E_j(𝔟) = Σ_{β ∈ 𝔟} w(β)·β^j/β̄^(j+1) is Hecke's series of φ_j at s = j + 1, and L(φ_j ⊗ φ, j + 1) = ½ Σ_u φ(u)·E_j(𝔟_u).

    Laguerre   ∂^r e(Aw) = r!·(−4πv)^(−r)·L_r^(κ−1)(4πAv)·e(Aw), so P(k) is a Hermite polynomial H_j in k
    Poisson    the ambiguity function of the Hermite function h_j multiplies the weight-1 step by 2^j·j!·L_j(πNy/2),
               and T^(j)_u = (−1)^j·2^(−3/4 − 2r − j/2)·n^(2j+1)·y^j·conj(∂^j G(z))/m, with ϑ₀ halved on odd k at odd j
               (unhalved, as here, 4 times that)
    raising    m·E_j(𝔟) = (−4π)^j·π·y^j·conj(∂^j G(z))/(√2·j!), as y^j R^j of Hecke's E₁ is j!·Σ (j'+kz̄)^j/(j'+kz)^(j+1)
    so         L(φ_j ⊗ φ, j + 1) = 2^((14j − 3)/4)·π^(j+1)·|ϑ^(j)_φ|²/((1 + δ)·j!·n^(2j+1)), with T'/2 for T' at odd j

G is G₁ (weights ε·(−1)^y) on all k and G₂ (weights ε) on odd k. At φ = (·/n) these are the L lines of (165), so of
(159), (163) and (164) at j = 1, 1, 2, and at n = 1 of (168).

Checks: the Laguerre form of the Maass derivative in exact rationals for r ≤ 12; the ambiguity function in mpmath;
each per-line identity at j ≤ 7 on the four shapes at every line of 9 n, n = 1 and mixed lines included; the summed
identity against PARI at every φ of n = 3, 11 and 17 at j = 1, 2, 3.

Controls, counted where they predict a different value: the other G; the weight κ + 1 for κ; no (−1)^j; θ_φ̄ for
θ_φ against PARI.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/sqrt2weightlines.py
"""

import math
from fractions import Fraction

import cypari2
import mpmath as mp

import numpy as np

import sqrt2lines as S

R2 = math.sqrt(2)
PS = ([], [3], [11], [17], [19], [41], [3, 11], [3, 17], [11, 17])
PARI_PS = ([3], [11], [17])
TOP_J = 7


def maass_terms(kappa, r):
    """∂^r e(Aw)/e(Aw) as {(i, e): c} for c·A^i·(4πv)^(−e), exact, weight kappa"""
    terms = {(0, 0): Fraction(1)}
    for s in range(r):
        k = kappa + 2 * s
        new = {}
        for (i, e), c in terms.items():
            new[(i + 1, e)] = new.get((i + 1, e), 0) + c
            new[(i, e + 1)] = new.get((i, e + 1), 0) + (e - k) * c
        terms = new
    return terms


def laguerre_terms(kappa, r):
    """r!·(−u)^r·L_r^(κ−1)(A/u) as {(i, r − i): c}"""
    out = {}
    for i in range(r + 1):
        c = Fraction((-1) ** (r - i) * math.comb(r, i))
        for t in range(i, r):
            c *= t + kappa
        out[(i, r - i)] = c
    return out


def maass(A, v, kappa, r):
    """∂^r e(Aw)/e(Aw) in floating point, over an array A"""
    return sum(float(c) * A ** i * (4 * np.pi * v) ** (-e) for (i, e), c in maass_terms(kappa, r).items())


def ambiguity():
    """∫ h_j(L + d/2) h_j(L − d/2) e^(iωL) dL against 2^j j! √π e^(−ρ/4) L_j(ρ/2), worst relative error"""
    mp.mp.dps = 30
    worst = 0
    for j in range(6):
        for d, w in ((0.3, 0.7), (1.1, -0.4), (2.0, 1.5)):
            def h(x):
                return mp.hermite(j, x) * mp.exp(-x * x / 2)
            lhs = mp.quad(lambda L: h(L + d / 2) * h(L - d / 2) * mp.exp(1j * w * L), [-mp.inf, mp.inf])
            rho = d * d + w * w
            rhs = 2 ** j * mp.factorial(j) * mp.sqrt(mp.pi) * mp.exp(-rho / 4) * mp.laguerre(j, 0, rho / 2)
            worst = max(worst, float(abs(lhs / rhs - 1)))
    return worst


def shape_parts(n, b, odd, delta, r, kappa_shift=0):
    """Σ_{k ≡ s} P(k)·e(k²τ) (all k) or Σ_{k ≡ s, k odd} (−4/k) P(k)·e(k²τ/4), over s mod n"""
    k = np.arange(-12 * n - 1, 12 * n + 2, 2) if odd else np.arange(-6 * n, 6 * n + 1)
    md = (8 if odd else 2) * n * n
    ph = (k * k % md) * (b % md) % md
    kf = k.astype(float)
    t = np.exp(2j * np.pi * ph / md - 2 * np.pi * R2 * kf ** 2 / md)
    if odd:
        t = t * np.where(k % 4 == 1, 1, -1)
    A = kf ** 2 / (8 if odd else 2)
    t = t * maass(A, R2 / n ** 2, 0.5 + delta + kappa_shift, r) * kf ** delta
    out = np.zeros(n, complex)
    np.add.at(out, k % n, t)
    return out


COEF = {}


def coef(four, top):
    """the coefficients of G in e(Nz/8) for N ≤ top, from the points of a² + 2c² = N"""
    if four not in COEF or len(COEF[four]) <= top:
        top = max(top, 4000)
        lim = math.isqrt(top) + 1
        a, c = np.meshgrid(np.arange(-lim, lim + 1), np.arange(-lim, lim + 1))
        N = (a * a + 2 * c * c).ravel()
        r = np.bincount(N[N <= top], minlength=top + 1).astype(float)
        r2 = np.zeros(top + 1)
        r4 = np.zeros(top + 1)
        r2[::2] = r[: top // 2 + 1]
        r4[::4] = r[: top // 4 + 1]
        COEF[four] = 2 * r4 - r if four else r - 2 * r2 + 2 * r4
    return COEF[four]


def dG(z, four, j):
    """∂^j G(z), G of weight 1 with the coefficients of sqrt2lines, its q-expansion summed until e(Nz/8) is below
    e^(-150)"""
    top = int(150 / (2 * np.pi * z.imag / 8)) + 50
    a = coef(four, top)[: top + 1]
    A = np.arange(top + 1) / 8.0
    return complex(np.sum(a * maass(A, z.imag, 1, j) * np.exp(2j * np.pi * A * z)))


def kappa_j(j, odd):
    r, delta = divmod(j, 2)
    return (-1) ** j * 4 ** (delta * odd) * 2 ** (-0.75 - 2 * r - j / 2)


SHAPES = ((False, 0, 1, 2, "all k, b odd"), (False, 1, 1, 2, "all k, b odd"), (True, 0, 0, 8, "odd k, b ≡ 0 mod 8"),
          (True, 1, 0, 8, "odd k, b ≡ 0 mod 8"), (True, 0, 1, 2, "odd k, b odd"), (True, 1, 1, 2, "odd k, b odd"))


def lines(ps):
    """the per-line identity at every j ≤ TOP_J on every shape, with its controls"""
    n = math.prod(ps)
    c = dict(n=0, mixed=0, ok=0, G=[0, 0], kap=[0, 0], sign=[0, 0])
    for odd, delta, res, mod, _ in SHAPES:
        if n == 1:
            b = res
        else:
            n, b = S.base(ps, res, mod)
        idx = np.arange(n)
        for j in range(delta, TOP_J + 1, 2):
            r = j // 2
            t = shape_parts(n, b, odd, delta, r)
            t_k = shape_parts(n, b, odd, delta, r, kappa_shift=1)
            for u in (u for u in range(1, n) if math.gcd(u, n) == 1) if n > 1 else [0]:
                m, n1, x, z = S.line(ps, n, b, u) if n > 1 else (1, 1, 0, 1j * R2)
                T = np.sum(t[u * idx % n] * t.conjugate())
                T_k = np.sum(t_k[u * idx % n] * t_k.conjugate())
                pred = kappa_j(j, odd) * n ** (2 * j + 1) * z.imag ** j * dG(z, odd, j).conjugate() / m
                other = kappa_j(j, odd) * n ** (2 * j + 1) * z.imag ** j * dG(z, not odd, j).conjugate() / m
                c["n"] += 1
                c["mixed"] += 1 < m < n
                c["ok"] += S.close(T, pred)
                for key, lhs, alt in (("G", T, other), ("kap", T_k, pred), ("sign", T, (-1) ** j * pred)):
                    if not S.close(alt if key != "kap" else T_k, pred if key != "kap" else T):
                        c[key][1] += 1
                        c[key][0] += S.close(lhs, alt)
    return n, c


def against_pari(pari, ps):
    """L(φ_j ⊗ φ, j + 1) at every φ nontrivial at each p | n, j = 1, 2, 3, on its shape, against PARI"""
    n = math.prod(ps)
    c = dict(n=0, ok=0, zero=0, hecke=0, ctl=[0, 0], feq=-999)
    top = int(40 * 16 * n)
    for j in (1, 2, 3):
        r, delta = divmod(j, 2)
        for odd in (False, True):
            _, b = S.base(ps, 0 if odd else 1, 8 if odd else 2)
            t = shape_parts(n, b, odd, delta, r)
            E = {}
            for u in (u for u in range(1, n) if math.gcd(u, n) == 1):
                m, n1, x, z = S.line(ps, n, b, u)
                E[u] = ((-4 * np.pi) ** j * np.pi * z.imag ** j * dG(z, odd, j).conjugate()
                        / (R2 * math.factorial(j) * m))
            N, beta, uu, A, C = S.lattice(n, b, top)
            wt = np.array([S.weight(odd)(a, cc) for a, cc in zip(A, C)])
            for ch in S.characters(ps):
                val = math.pi ** (j + 1) * 2 ** ((14 * j - 3) / 4) * abs(np.sum(ch * t)) ** 2 / (
                    (1 + delta) * math.factorial(j) * n ** (2 * j + 1)) * (4 if odd and delta else 1) ** -1
                c["n"] += 1
                a = np.zeros(top + 1)
                np.add.at(a, N, (beta ** (2 * j + 1) * ch[uu]).real * wt / 2)
                vec = pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]")
                best = None
                for root in (1, -1):
                    ld = pari.lfuncreate([vec, 0, [0, 1], 2 * j + 2, 256 * n * n, root])
                    feq = float(pari.lfuncheckfeq(ld))
                    if best is None or feq < best[0]:
                        best = (feq, ld)
                c["feq"] = max(c["feq"], best[0])
                lv = float(pari.real(pari.lfun(best[1], j + 1)))
                hk = (sum(ch[k] * v for k, v in E.items()) / 2).real
                c["ok"] += S.close(lv, val)
                c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
                c["hecke"] += S.close(hk, lv)
                if np.abs(ch.imag).max() > 1e-9 and abs(val) > 1e-9:
                    alt = val * abs(np.sum(ch.conjugate() * t)) ** 2 / abs(np.sum(ch * t)) ** 2
                    if not S.close(alt, val):
                        c["ctl"][1] += 1
                        c["ctl"][0] += S.close(lv, alt)
    return n, c


def main():
    lag = all(maass_terms(Fraction(kk, 2), r) == laguerre_terms(Fraction(kk, 2), r) for kk in (1, 2, 3)
              for r in range(13))
    print(f"∂^r e(Aw) = r!·(−4πv)^(−r)·L_r^(κ−1)(4πAv) exactly at κ = 1/2, 1, 3/2 and r ≤ 12: {lag}")
    print(f"the ambiguity function of h_j, j ≤ 5, at three points each: worst relative error {ambiguity():.0e}")
    for ps in PS:
        n, c = lines(ps)
        name = f"{n} = {'·'.join(map(str, ps))}" if len(ps) > 1 else str(n)
        print(f"n = {name}: {c['n']} line identities at j ≤ {TOP_J} on six shapes ({c['mixed']} on mixed lines): "
              f"{c['ok']} hold; the other G (control) at {c['G'][0]} of {c['G'][1]}, κ + 1 (control) at "
              f"{c['kap'][0]} of {c['kap'][1]}, no (−1)^j (control) at {c['sign'][0]} of {c['sign'][1]}", flush=True)
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(40)
    for ps in PARI_PS:
        n, c = against_pari(pari, ps)
        print(f"n = {n}, j = 1, 2, 3, both shapes, every φ nontrivial at each prime: {c['ok']} of {c['n']} "
              f"L-values against PARI ({c['zero']} with both sides 0), the Hecke step at {c['hecke']}; worst "
              f"functional equation 2^{c['feq']:.0f}; θ_φ̄ (control) at {c['ctl'][0]} of "
              f"{c['ctl'][1]}", flush=True)


if __name__ == "__main__":
    main()
