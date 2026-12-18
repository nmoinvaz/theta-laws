"""Law (176), the L line over Q(√−7) at every character, and each step of its proof.

Let n be odd and squarefree with every prime split in K = Q(√−7), b² ≡ −7 mod 16n², τ = (b + √−7)/(8n²),
q = ∏ q_p with √−7 ≡ b mod q_p, and φ a character of (Z/n)* nontrivial at each prime of n. With
θ_φ(τ) = Σ_k φ(k)·e(k²τ):

    L(E ⊗ φ, 1) = π·|θ_φ(τ)|²/(28^(1/4)·n)

E is 49a1, y² + xy = x³ − x² − 2x − 1, with Hecke character ψ(β) = ε(β)·β, ε((a + c√−7)/2) = (a/7).
L(E ⊗ φ, s) = ½ Σ_β ε(β)·φ(β̄/β mod q)·β·Nβ^(−s) over β prime to n. At φ = (·/n), n ≡ 1 mod 4, this is
L(E⁽ⁿ⁾, 1), and the line is Theorem 3.2 of Rodriguez Villegas and Yang at k = 0, D = 7.

The proof, with the line of u ∈ (Z/n)*: m = ∏_{p ∤ u − 1} p, n' = n/m, x odd with 7 | x and
x ≡ b(1 + u)/(1 − u) mod m, 𝔟 = mZ + n'(x + √−7)/2·Z, z = n'(x + √−7)/(2m), Θ(w) = Σ_{γ ∈ O_K} e(Nγ·w):

    Hecke    L = ½ Σ_u φ(u)·E(𝔟_u), E(𝔟) = Σ_{β ∈ 𝔟} ε(β)/β̄
    expand   (√7·m/(2π))·E(𝔟) = conj Θ(z/7)
    Poisson  T_u = (√2/7^(1/4))·(n/m)·conj Θ(z/7), T_u = Σ_{k ≡ ul} e(k²τ − l²τ̄)
    so       T_u = (7^(1/4)/√2)·(n/π)·E(𝔟_u) at every line.

Checks: each step at every line of 10 n, mixed lines included, at both classes of b mod 8; the line against
PARI at every φ of n = 11, 23, 29, 37 and 253; at φ = (·/n), against L(E⁽ⁿ⁾, 1) from PARI's twist of 49a1.

With the line at φ = (·/p), the square-root identity for Rodriguez Villegas's B(1, p) at split p ≡ 1 mod 4 is
|θ_p(τ)|² = (4·28^(1/4)/√7)·Ω·√p·B(1, p)², Ω = Γ(1/7)Γ(2/7)Γ(4/7)/(4π²). The script checks this too, with B(1, p)
from his formula at both quartic characters.

Controls, counted at the lines where they predict a different value: x ≡ 7 + 2m mod 14 for x ≡ 7 in the
expansion; Θ for conj Θ in the Poisson step; ε = 1 in the line; θ_φ̄ for θ_φ against PARI.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/sqrt7lines.py
"""

import cmath
import math

import cypari2
import mpmath as mp
import numpy as np

from hexcomposite import crt
from ringclass import hecke
from sqrt2lines import characters, close

S7 = math.sqrt(7)
PS = ([11], [23], [29], [37], [43], [53], [11, 23], [11, 29], [11, 37], [23, 29])
PARI_PS = ([11], [23], [29], [37], [11, 23])
TWISTS = (29, 37, 53, 109, 113, 137, 149, 193, 197, 253, 317, 389)


def base(ps, res):
    """n and b with b² ≡ −7 mod 16n², b ≡ res mod 8"""
    n = math.prod(ps)
    rs = []
    for p in ps:
        r = next(r for r in range(p) if (r * r + 7) % p == 0)
        rs.append((r - (r * r + 7) * pow(2 * r, -1, p * p)) % (p * p))
    b = crt([crt(rs, [p * p for p in ps]), res], [n * n, 8])
    assert (b * b + 7) % (16 * n * n) == 0
    return n, b


def partial(n, b):
    """θ_r(τ) = Σ_{k ≡ r mod n} e(k²τ), over r mod n"""
    k = np.arange(-6 * n, 6 * n + 1)
    md = 8 * n * n
    ph = (k * k % md) * (b % md) % md
    t = np.exp(2j * np.pi * ph / md - 2 * np.pi * S7 * k.astype(float) ** 2 / md)
    out = np.zeros(n, complex)
    np.add.at(out, k % n, t)
    return out


def dot(v, w):
    """4·Re(v·w̄) for v = (a + c√−7)/2 stored as (a, c)"""
    return v[0] * w[0] + 7 * v[1] * w[1]


def cx(v):
    return (v[0] + v[1] * 1j * S7) / 2


def reduced(v1, v2):
    """a reduced basis of v1Z + v2Z, Im(v2/v1) > 0, by exact Gauss reduction"""
    while True:
        if dot(v2, v2) < dot(v1, v1):
            v1, v2 = v2, v1
        t = (2 * dot(v2, v1) + dot(v1, v1)) // (2 * dot(v1, v1))
        if t == 0:
            break
        v2 = (v2[0] - t * v1[0], v2[1] - t * v1[1])
    if v2[1] * v1[0] - v2[0] * v1[1] < 0:
        v2 = (-v2[0], -v2[1])
    return v1, v2


def leg7(a):
    return (0, 1, 1, -1, 1, -1, -1)[a % 7]


def eis(v1, v2, wt):
    """Σ_{β ∈ v1Z + v2Z} w(β)/β̄, Hecke-regularized, in a reduced basis"""
    v1, v2 = reduced(v1, v2)
    c = np.zeros((7, 7))
    for j in range(7):
        for k in range(7):
            c[j, k] = wt(j * v1[0] + k * v2[0])
    return hecke(c, 7, cx(v2) / cx(v1)).conjugate() / cx(v1).conjugate()


def big_theta(w):
    """Θ(w) = Σ_{a ≡ c mod 2} e((a² + 7c²)/4·w)"""
    r = int(math.sqrt(4 * 60 / (2 * math.pi * w.imag))) + 3
    a = np.arange(-r, r + 1)
    A, C = np.meshgrid(a, a)
    N = ((A * A + 7 * C * C) // 4)[(A - C) % 2 == 0]
    return complex(np.sum(np.exp(2j * np.pi * w * N)))


def line(ps, n, b, u, shift=0):
    """m, n', x and z of the line of u, x ≡ 7 mod 14, or x + 2m·shift"""
    m = math.prod(p for p in ps if (u - 1) % p)
    x = crt([b * (1 + u) * pow(1 - u, -1, m) % m, 7], [m, 14]) if m > 1 else 7
    x += 2 * m * shift
    return m, n // m, x, n // m * (x + 1j * S7) / (2 * m)


def steps(ps, res):
    """the expansion, the Poisson sum and the per-line identity at every line"""
    n, b = base(ps, res)
    t = partial(n, b)
    idx = np.arange(n)
    c = dict(n=0, mixed=0, exp=0, poi=0, line=0)
    for key in ("exp", "poi", "line"):
        c[key + "_ctl"], c[key + "_lines"] = 0, 0

    def control(key, lhs, good, bad):
        """a control counts only where it predicts a different value"""
        if not close(good, bad):
            c[key + "_lines"] += 1
            c[key + "_ctl"] += close(lhs, bad)

    E = {}
    for u in (u for u in range(1, n) if math.gcd(u, n) == 1):
        m, n1, x, z = line(ps, n, b, u)
        e = eis((2 * m, 0), (n1 * x, n1), leg7)
        e_ctl = eis((2 * m, 0), (n1 * x, n1), lambda a: 1)
        z_ctl = line(ps, n, b, u, 1)[3]
        g = big_theta(z / 7)
        T = np.sum(t[u * idx % n] * t.conjugate())
        c["n"] += 1
        c["mixed"] += 1 < m < n
        lhs = S7 * m / (2 * math.pi) * e
        c["exp"] += close(lhs, g.conjugate())
        control("exp", lhs, g.conjugate(), big_theta(z_ctl / 7).conjugate())
        k = 2 ** 0.5 / 7 ** 0.25 * n / m
        c["poi"] += close(T, k * g.conjugate())
        control("poi", T, k * g.conjugate(), k * g)
        k = 7 ** 0.25 / 2 ** 0.5 * n / math.pi
        c["line"] += close(T, k * e)
        control("line", T, k * e, k * e_ctl)
        E[u] = e
    return n, b, c, t, E


def lattice(n, b, top):
    """β = (a + c√−7)/2 prime to 7n with Nβ ≤ top: Nβ, β, u = β̄/β mod q, a"""
    lim = math.isqrt(4 * top) + 2
    A, C = np.meshgrid(np.arange(-lim, lim + 1), np.arange(-lim, lim + 1))
    A, C = A.ravel(), C.ravel()
    ok = (A - C) % 2 == 0
    A, C = A[ok], C[ok]
    N = (A * A + 7 * C * C) // 4
    ok = (N > 0) & (N <= top) & (np.gcd(N, 7 * n) == 1)
    A, C, N = A[ok], C[ok], N[ok]
    s = b % n
    h = pow(2, -1, n)
    u = np.array([(a - c * s) * h % n * pow(int((a + c * s) * h % n), -1, n) % n for a, c in zip(A, C)])
    return N, cx((A, C)), u, A


def lseries(pari, a, cond):
    vec = pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]")
    best = None
    for root in (1, -1):
        ld = pari.lfuncreate([vec, 0, [0, 1], 2, cond, root])
        feq = float(pari.lfuncheckfeq(ld))
        if best is None or feq < best[0]:
            best = (feq, ld)
    return float(pari.real(pari.lfun(best[1], 1))), best[0]


def against_pari(pari, ps):
    """the line at every φ nontrivial at each p | n, against PARI"""
    n = math.prod(ps)
    c = dict(n=0, odd=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, feq=-999)
    top = 40 * 7 * n
    _, b, _, t, E = steps(ps, 3)
    N, beta, u, A = lattice(n, b, top)
    wt = np.array([leg7(int(a)) for a in A])
    for ch in characters(ps):
        c["n"] += 1
        c["odd"] += ch[-1].real < 0
        a = np.zeros(top + 1)
        np.add.at(a, N, (beta * ch[u]).real * wt / 2)
        lv, feq = lseries(pari, a, 49 * n * n)
        c["feq"] = max(c["feq"], feq)
        val = math.pi * abs(np.sum(ch * t)) ** 2 / (28 ** 0.25 * n)
        hk = sum(ch[k] * v for k, v in E.items()) / 2
        c["ok"] += close(lv, val)
        c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
        c["hecke"] += close(hk, lv)
        if np.abs(ch.imag).max() > 1e-9 and abs(val) > 1e-9:
            c["cplx"] += 1
            c["ctl"] += close(lv, math.pi * abs(np.sum(ch.conjugate() * t)) ** 2 / (28 ** 0.25 * n))
    return n, c


def twists(pari):
    """at φ = (·/n), n ≡ 1 mod 4: π·θ_n(τ)²/(28^(1/4)·n) against L(E⁽ⁿ⁾, 1) from PARI"""
    e = pari.ellinit([1, -1, 0, -2, -1])
    out = []
    for n in TWISTS:
        ps = [int(p) for p in pari.factor(n)[0]]
        _, b = base(ps, 3)
        t = partial(n, b)
        leg = np.array([int(pari.kronecker(r, n)) for r in range(n)])
        val = math.pi * abs(np.sum(leg * t)) ** 2 / (28 ** 0.25 * n)
        lv = float(pari.ellL1(pari.elltwist(e, n)))
        out.append((n, close(lv, val), abs(lv) < 1e-9))
    return out


def th12(z):
    """θ_{1/2}(z) = Σ_{k ≥ 1 odd} e^(πik²z/4), at each z of an array"""
    z = np.atleast_1d(z)
    top = int(math.sqrt(4 * 40 / (math.pi * z.imag.min()))) + 3
    k = np.arange(1, top, 2).astype(float)
    return np.exp(1j * np.pi * np.outer(z, k * k) / 4).sum(axis=1)


def rv_b(p, ch):
    """Rodriguez Villegas's B(1, p) at the quartic character ch"""
    ns = np.arange(1, 16 * p, 16)
    z7 = (1 + 1j * S7) / 2
    num = np.sum(ch[(ns * ns + 7) % p] * th12((ns + 1j * S7) / (2 * p))) + math.sqrt(p) * th12(p * z7)[0]
    gauss = sum(ch[x] * cmath.exp(2j * math.pi * x / p) for x in range(1, p))
    c7 = ch[7 % p]
    S = {(1, 0): 2, (0, 1): 1 - 1j, (-1, 0): 2j, (0, -1): 1 + 1j}[(round(c7.real), round(c7.imag))]
    return complex(num / (S * gauss * th12(z7)[0]))


def rv_reduction(pari):
    """|θ_p(τ)|² = (4·28^(1/4)/√7)·Ω·√p·B(1, p)² at the split p ≡ 1 mod 4 below 400"""
    om = float(mp.gamma(mp.mpf(1) / 7) * mp.gamma(mp.mpf(2) / 7) * mp.gamma(mp.mpf(4) / 7) / (4 * mp.pi ** 2))
    out = []
    for p in (p for p in range(5, 400, 4) if pari.isprime(p) and p % 7 in (1, 2, 4)):
        g = int(pari.znprimroot(p).lift())
        ch = np.zeros(p, complex)
        for e in range(p - 1):
            ch[pow(g, e, p)] = 1j ** e
        bs = [rv_b(p, c) for c in (ch, ch.conjugate())]
        integral = all(abs(b - round(b.real)) < 1e-8 for b in bs)
        _, b = base([p], 3)
        t = partial(p, b)
        leg = np.array([int(pari.kronecker(r, p)) for r in range(p)])
        lhs = abs(np.sum(leg * t)) ** 2
        out.append((p, integral, all(close(lhs, 4 * 28 ** 0.25 / S7 * om * math.sqrt(p) * x.real ** 2) for x in bs),
                    round(bs[0].real)))
    return out


def main():
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(40)
    for ps in PS:
        name = f"{math.prod(ps)} = {'·'.join(map(str, ps))}" if len(ps) > 1 else str(ps[0])
        for res in (3, 5):
            n, b, c, _, _ = steps(ps, res)
            print(f"n = {name}, b ≡ {res} mod 8: {c['n']} lines ({c['mixed']} mixed); expansions at {c['exp']}, with "
                  f"x + 2m (control) at {c['exp_ctl']} of {c['exp_lines']}; Poisson sums at {c['poi']}, with Θ for "
                  f"conj Θ (control) at {c['poi_ctl']} of {c['poi_lines']}; per-line identities at {c['line']}, with "
                  f"ε = 1 (control) at {c['line_ctl']} of {c['line_lines']}", flush=True)
    for ps in PARI_PS:
        n, c = against_pari(pari, ps)
        print(f"n = {n}: {c['n']} characters nontrivial at each prime ({c['odd']} odd); the line at {c['ok']} "
              f"({c['zero']} with both sides 0), the Hecke step at {c['hecke']}; worst functional equation "
              f"2^{c['feq']:.0f}; θ_φ̄ (control) at {c['ctl']} of {c['cplx']}", flush=True)
    out = twists(pari)
    print(f"φ = (·/n) against L(E⁽ⁿ⁾, 1) of PARI's twist of 49a1, at n = {', '.join(str(n) for n, _, _ in out)}: "
          f"{sum(ok for _, ok, _ in out)} of {len(out)} ({sum(z for _, _, z in out)} with L = 0)")
    out = rv_reduction(pari)
    print(f"|θ_p(τ)|² = (4·28^(1/4)/√7)·Ω·√p·B(1, p)² at the {len(out)} split p ≡ 1 mod 4 below 400, both quartic "
          f"characters: B(1, p) an integer at {sum(i for _, i, _, _ in out)}, the identity at "
          f"{sum(o for _, _, o, _ in out)}; |B(1, p)| = {', '.join(f'{abs(b)} ({p})' for p, _, _, b in out)}")


if __name__ == "__main__":
    main()
