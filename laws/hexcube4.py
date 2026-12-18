"""Law (182): the lines of y² = x³ + 4, the cubic twist of (19)'s curve by 2, over Q(√−3).

Let n be squarefree with every prime ≡ 1 mod 3, b, q and w as in (19) with n for p, and φ a character of (Z/n)*
nontrivial at each prime of n. Take b₃ ≡ 3 mod 6 with b₃ ≡ b mod n², τ' = (b₃ + √−3)/(6n²), and
ϑ_φ(v) = Σ_k φ(k)·ω^k·e(k²v). For β ≡ 1 mod 2√−3 let β ≡ ω^j(β) mod 3. E⁽⁴⁾: y² = x³ + 4 multiplies each term of
L(E ⊗ φ, s) by ω^j(β), and E⁽¹⁶⁾: y² = x³ + 16 by ω^(2j(β)). Then

    (182)  L(E⁽⁴⁾ ⊗ φ, 1) = π·|ϑ_φ(τ')|²/(c·n),  c = √(27 + 18√3)/2 if φ(w) = 1,  c = √(18√3 − 27)/2 if φ(w) = ω²
           ϑ_φ(τ') = 0 and L(E⁽⁴⁾ ⊗ φ, 1) = 0 if φ(w) = ω
           L(E⁽¹⁶⁾ ⊗ φ, 1) = 0 if φ(w) ≠ 1

At a prime p, ϑ_r + ω·ϑ_(wr) + ω²·ϑ_(w²r) = 0 for r ≢ 0 mod p. At φ = (·/n), φ(w) = 1 and the first line is L(1) of
y² = x³ + 4n³ at n ≡ 1 mod 4 and of y² = x³ − 4n³ at n ≡ 3 mod 4.

Per line, with the lines of (19): T_u = Σ_{k ≡ ul (n)} ω^(k−l)·e(k²τ' − l²τ̄'). For a cube root of unity ζ and
c mod 3 let E_c(𝔟) = Σ ζ̄^c·ω^j(β)/β̄ over β ∈ 𝔟 with β ≡ ζ mod 2√−3, and E¹⁶_c(𝔟) the same with ω^(2j(β)), so
E⁽⁴⁾(𝔟) = (E_0 + E_1 + E_2)/3. With B(v) = Σ_γ ω^(−(γ mod √−3))·e(Nγ·v) over O_K, B₁(v) the same over
γ ≡ 1 mod 2, b' = conj B(2z/3), β' = conj B₁(z/6), and z, η, m of the line:

    expand    (2√3·m/π)·E_1 = 2(b' + √3·η·β'),  (2√3·m/π)·E_2 = 2(b' − √3·η·β'),  E_0 = E¹⁶_1 = E¹⁶_2 = 0
    Poisson   (√2/3^(1/4))·(m/n)·T_u = b' − η·β'
    so        (4/√(2√3))·T_u = (n/π)·[(√3 + 1)·E_2(𝔟_u) + (√3 − 1)·E_1(𝔟_u)]
    rotation  E_c(𝔟_(uw)) = ω^(2−c)·E_c(𝔟_u) and E¹⁶_c(𝔟_(uw)) = ω^(−c)·E¹⁶_c(𝔟_u)

Checks: the first line against PARI at every φ with φ(w) ≠ ω of 12 n; ϑ_φ(τ') = 0 and the line sum of E⁽⁴⁾ at
φ(w) = ω; E⁽¹⁶⁾ ⊗ φ against PARI at φ(w) ≠ 1, with its root number; the relation at the primes; φ = (·/n)
against L(1) of PARI's y² = x³ ± 4n³ at every squarefree n < 1500 with every prime ≡ 1 mod 3; each step at every
line of 12 n.

Controls, counted where they predict a different value: θ_φ(τ'), without ω^k, and ϑ_φ̄ for ϑ_φ against PARI; the
constant of the other class against PARI; ω² for ω in the relation; b' − √3ηβ' for E_1 in the expansion;
b' + ηβ' in the Poisson sum; T_(1/u) for T_u in the per-line identity; at φ = (·/n), L(1) of y² = x³ ∓ 4n³.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/hexcube4.py
"""

import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import ringcomposite as R  # noqa: E402
from common import isprime  # noqa: E402
from ringclass import hecke  # noqa: E402

S3 = math.sqrt(3)
OM = complex(-0.5, S3 / 2)
CS = {0: math.sqrt(27 + 18 * S3) / 2, 2: math.sqrt(18 * S3 - 27) / 2}
ZETA = {(1, 0): 0, (0, 1): 1, (1, 1): 2}
JCLS = {(1, 0): 0, (0, 1): 1, (2, 2): 2}
PARI_PS = ([7], [13], [19], [31], [37], [43], [61], [67], [73], [79], [7, 13], [7, 19])
PRIMES = ([7], [13], [19], [31], [37], [43])


def shift(n, b):
    """B ≡ 3 mod 6 with B ≡ b mod n²"""
    return R.crt([b % (n * n), 3], [n * n, 6])


def theta(n, B, weighted=True):
    """ϑ_r(τ') = Σ_{k ≡ r mod n} ω^k·e(k²τ') over r mod n, τ' = (B + √−3)/(6n²); θ_r(τ') without ω^k"""
    md = 6 * n * n
    top = int(n * math.sqrt(6 * 45 / (2 * math.pi * S3))) + 6
    k = np.arange(-top, top + 1)
    ph = (k * k % md) * (B % md) % md
    t = np.exp(2j * np.pi * ph / md - 2 * np.pi * S3 * k.astype(float) ** 2 / md)
    if weighted:
        t = t * OM ** (k % 3)
    out = np.zeros(n, complex)
    np.add.at(out, k % n, t)
    return out


def eis(m, n1, x, c, e):
    """E_c(𝔟) for e = 1, E¹⁶_c(𝔟) for e = 2, by Hecke's expansion in a reduced basis of 𝔟"""
    return eis_basis(*R.reduced(m, n1, x), c, e)


def eis_basis(v1, v2, c, e):
    """E_c or E¹⁶_c of v1·Z + v2·Z, for a reduced basis with Im(v2/v1) > 0"""
    t = np.zeros((24, 24), complex)
    for j in range(24):
        for k in range(24):
            X, Y = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            if (X + Y) % 3 == 1 and (X % 2, Y % 2) != (0, 0):
                t[j, k] = OM ** (-c * ZETA[(X % 2, Y % 2)] + e * JCLS[(X % 3, Y % 3)])
    return hecke(t.conjugate(), 24, R.cx(v2) / R.cx(v1)).conjugate() / R.cx(v1).conjugate()


def bser(v, odd):
    """B(v) = Σ_γ ω^(−(γ mod √−3))·e(Nγ·v), over γ ≡ 1 mod 2 if odd"""
    n = int(math.sqrt(60 / (2 * math.pi * v.imag))) + 3
    X, Y = np.meshgrid(np.arange(-n - 1, n + 2), np.arange(-n - 1, n + 2))
    if odd:
        X, Y = 2 * X + 1, 2 * Y
    N = X * X - X * Y + Y * Y
    return complex(np.sum(OM ** (-((X + Y) % 3)) * np.exp(2j * np.pi * v * N)))


def classes(ch, w):
    """a with φ(w) = ω^a"""
    return min(range(3), key=lambda a: abs(ch[w] - OM ** a))


def lvalue(pari, ch, lat, e, level, top):
    """L(1) of Σ β·ω^(e·j(β))·φ(β̄/β mod q)·Nβ^(−s) by PARI, with the root number ±1 that passes"""
    N, beta, u, jc = lat
    a = np.zeros(top + 1)
    np.add.at(a, N, (beta * ch[u] * OM ** (e * jc)).real)
    vec = pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]")
    best = None
    for root in (1, -1):
        ld = pari.lfuncreate([vec, 0, [0, 1], 2, level, root])
        feq = float(pari.lfuncheckfeq(ld))
        if best is None or feq < best[0]:
            best = (feq, root, ld)
    return float(pari.real(pari.lfun(best[2], 1))), best[0], best[1]


def jlattice(n, w, top):
    """R.lattice with j(β) of each β"""
    N, beta, u = R.lattice(n, w, top)
    X = np.round(beta.real + beta.imag / S3).astype(int)
    Y = np.round(2 * beta.imag / S3).astype(int)
    return N, beta, u, np.array([JCLS[(x % 3, y % 3)] for x, y in zip(X, Y)])


def against_pari(ps):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(40)
    n, b, w = R.base(ps)
    top = int(20 * math.sqrt(108) * n)
    lat = jlattice(n, w, top)
    B = shift(n, b)
    th, plain = theta(n, B), theta(n, B, False)
    E = {uu: [eis(*R.line(ps, n, w, uu)[:3], cc, 1) for cc in range(3)] for uu in range(1, n) if math.gcd(uu, n) == 1}
    c = dict(n=0, odd=0, live=0, ok=0, zero=0, feq=-999, ctl=0, cplx=0, pctl=0, plines=0, cc=0, ccn=0, w=0, wz=0,
             wsum=0, s=0, sok=0, sroot=0, sfeq=-999)
    for ch in R.characters(ps):
        a = classes(ch, w)
        c["n"] += 1
        c["odd"] += ch[-1].real < 0
        if a == 1:
            c["w"] += 1
            c["wz"] += abs(np.sum(ch * th)) < 1e-9 * n
            c["wsum"] += abs(sum(ch[uu] * (e[0] + e[1] + e[2]) / 3 for uu, e in E.items())) < 1e-9
        else:
            lv, feq, _ = lvalue(pari, ch, lat, 1, 108 * n * n, top)
            c["live"] += 1
            c["feq"] = max(c["feq"], feq)
            val = math.pi * abs(np.sum(ch * th)) ** 2 / (CS[a] * n)
            c["ok"] += R.close(lv, val)
            c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
            if abs(lv) > 1e-9:
                c["ccn"] += 1
                c["cc"] += R.close(lv, val * CS[a] / CS[2 - a])
            bar = math.pi * abs(np.sum(ch.conjugate() * th)) ** 2 / (CS[a] * n)
            if not R.close(bar, val):
                c["cplx"] += 1
                c["ctl"] += R.close(lv, bar)
            alt = math.pi * abs(np.sum(ch * plain)) ** 2 / (CS[a] * n)
            if not R.close(alt, val):
                c["plines"] += 1
                c["pctl"] += R.close(lv, alt)
        if a != 0:
            lv, feq, root = lvalue(pari, ch, lat, 2, 108 * n * n, top)
            c["s"] += 1
            c["sok"] += abs(lv) < 1e-9
            c["sroot"] += root == -1
            c["sfeq"] = max(c["sfeq"], feq)
    return n, c


def relation(ps):
    n, b, w = R.base(ps)
    th = theta(n, shift(n, b))
    r = np.arange(1, n)
    good = th[r] + OM * th[w * r % n] + OM ** 2 * th[w * w * r % n]
    bad = th[r] + OM ** 2 * th[w * r % n] + OM * th[w * w * r % n]
    scale = np.abs(th).max()
    return n, int(np.sum(np.abs(good) < 1e-12 * scale)), int(np.sum(np.abs(bad) < 1e-12 * scale)), n - 1


def per_line(ps):
    n, b, w = R.base(ps)
    t = theta(n, shift(n, b))
    idx = np.arange(n)
    us = [u for u in range(1, n) if math.gcd(u, n) == 1]
    E = {u: [eis(*R.line(ps, n, w, u)[:3], cc, 1) for cc in range(3)] for u in us}
    F = {u: [eis(*R.line(ps, n, w, u)[:3], cc, 2) for cc in range(3)] for u in us}
    c = dict(n=0, mixed=0, e1=0, e2=0, e0=0, f0=0, poi=0, sc=0, pc=0, e_ctl=0, poi_ctl=0, line=0, ctl=0, lines=0,
             rot=0)
    k = 4 / math.sqrt(2 * S3)
    for u in us:
        m, _, _, z, eta = R.line(ps, n, w, u)
        T = np.sum(t[u * idx % n] * t.conjugate())
        bb, be = np.conjugate(bser(2 * z / 3, False)), np.conjugate(bser(z / 6, True))
        e0, e1, e2 = E[u]
        s = 2 * S3 * m / math.pi
        c["e1"] += R.close(s * e1, 2 * (bb + S3 * eta * be))
        c["e2"] += R.close(s * e2, 2 * (bb - S3 * eta * be))
        c["e0"] += abs(e0) < 1e-10
        c["f0"] += abs(F[u][1]) < 1e-10 and abs(F[u][2]) < 1e-10
        lhs = math.sqrt(2) / 3 ** 0.25 * m / n * T
        c["poi"] += R.close(lhs, bb - eta * be)
        if not R.close(bb + S3 * eta * be, bb - S3 * eta * be):
            c["sc"] += 1
            c["e_ctl"] += R.close(s * e1, 2 * (bb - S3 * eta * be))
        if not R.close(bb + eta * be, bb - eta * be):
            c["pc"] += 1
            c["poi_ctl"] += R.close(lhs, bb + eta * be)
        rhs = n / math.pi * ((S3 + 1) * e2 + (S3 - 1) * e1)
        c["line"] += R.close(k * T, rhs)
        Ti = np.sum(t[pow(u, -1, n) * idx % n] * t.conjugate())
        if not R.close(Ti, T):
            c["lines"] += 1
            c["ctl"] += R.close(k * Ti, rhs)
        uw = u * w % n
        c["rot"] += all(R.close(E[uw][cc], OM ** (2 - cc) * E[u][cc]) and R.close(F[uw][cc], OM ** (-cc) * F[u][cc])
                        for cc in range(3))
        c["n"] += 1
        c["mixed"] += 1 < m < n
    return n, c


def twists(top):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    out = dict(n1=0, ok1=0, z1=0, n3=0, ok3=0, z3=0, ctl=0, cn=0)
    for n in range(7, top, 2):
        fa = pari.factor(n)
        ps = [int(p) for p in fa[0]]
        if any(int(x) > 1 for x in fa[1]) or any(p % 3 != 1 for p in ps) or not all(isprime(p) for p in ps):
            continue
        _, b, _ = R.base(ps)
        phi = np.array([int(pari.kronecker(r, n)) for r in range(n)])
        val = math.pi * abs(np.sum(phi * theta(n, shift(n, b)))) ** 2 / (CS[0] * n)
        sg = 1 if n % 4 == 1 else -1
        lv = float(pari.ellL1(pari.ellinit([0, 0, 0, 0, 4 * sg * n ** 3])))
        alt = float(pari.ellL1(pari.ellinit([0, 0, 0, 0, -4 * sg * n ** 3])))
        key = "1" if sg == 1 else "3"
        out["n" + key] += 1
        out["ok" + key] += R.close(lv, val)
        out["z" + key] += abs(lv) < 1e-9
        if not R.close(alt, val):
            out["cn"] += 1
            out["ctl"] += R.close(alt, val)
    return out


def main():
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, c in pool.imap(against_pari, PARI_PS):
            print(f"n = {n}: {c['n']} characters nontrivial at each prime ({c['odd']} odd). At the {c['live']} with "
                  f"φ(w) ≠ ω the first line at {c['ok']} ({c['zero']} with both sides 0), worst functional equation "
                  f"2^{c['feq']:.0f}; ϑ_φ̄ (control) at {c['ctl']} of {c['cplx']}, θ_φ(τ') (control) at {c['pctl']} "
                  f"of {c['plines']}, the other class's c (control) at {c['cc']} of {c['ccn']}. At the {c['w']} with "
                  f"φ(w) = ω, "
                  f"ϑ_φ(τ') = 0 at {c['wz']} and the line sum 0 at {c['wsum']}. E⁽¹⁶⁾ ⊗ φ at the {c['s']} with "
                  f"φ(w) ≠ 1: root number −1 at {c['sroot']}, L = 0 at {c['sok']}, worst functional equation "
                  f"2^{c['sfeq']:.0f}", flush=True)
        for n, good, bad, tot in pool.imap(relation, PRIMES):
            print(f"p = {n}: ϑ_r + ωϑ_(wr) + ω²ϑ_(w²r) = 0 at {good} of {tot} r, with ω² for ω (control) at {bad}",
                  flush=True)
        for n, c in pool.imap(per_line, R.STEPS):
            print(f"n = {n}: {c['n']} lines ({c['mixed']} mixed); expansions of E_1 at {c['e1']} and E_2 at "
                  f"{c['e2']}, E_0 = 0 at {c['e0']}, E¹⁶_1 = E¹⁶_2 = 0 at {c['f0']}; Poisson sums at {c['poi']}, "
                  f"with b' − √3ηβ' for E_1 (control) at {c['e_ctl']} of {c['sc']} and b' + ηβ' (control) at "
                  f"{c['poi_ctl']} of {c['pc']}; per-line identity at {c['line']}, with T_(1/u) (control) at "
                  f"{c['ctl']} of {c['lines']}; rotations at {c['rot']}", flush=True)
    t = twists(1500)
    print(f"φ = (·/n) at squarefree n < 1500 with every prime ≡ 1 mod 3: L(y² = x³ + 4n³, 1) at {t['ok1']} of the "
          f"{t['n1']} n ≡ 1 mod 4 ({t['z1']} with L = 0); L(y² = x³ − 4n³, 1) at {t['ok3']} of the {t['n3']} "
          f"n ≡ 3 mod 4 ({t['z3']} with L = 0); y² = x³ ∓ 4n³ (control) at {t['ctl']} of {t['cn']}", flush=True)


if __name__ == "__main__":
    main()
