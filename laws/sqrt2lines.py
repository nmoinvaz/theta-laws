"""The L line of law (158), at every character, and each step of its proof.

Let n be odd and squarefree with every prime ≡ 1 or 3 mod 8, b² ≡ −2 mod n², τ = (b + √−2)/(2n²), q = ∏ q_p with
q_p² | b − √−2, and φ a character of (Z/n)* nontrivial at each prime of n. With θ_φ(τ) = Σ_k φ(k)·e(k²τ) and
ϑ_φ(z) = Σ_k (−4/k)·φ(k)·e(k²z):

    L(E⁽⁻¹⁾ ⊗ φ, 1) = π·|θ_φ(τ)|²/(2^(3/4)·n)    at odd b
    L(E ⊗ φ, 1)     = π·|ϑ_φ(τ/4)|²/(2^(3/4)·n)  at every b

E is y² = x³ + 4x² + 2x, with Hecke character ψ(β) = ε(β)·β, ε(x + y√−2) = (−2/x)·(−1)^[4 ∤ y] (Hashimoto, Long and
Yang, Lemma 3). E⁽⁻¹⁾ multiplies ε by (−1)^y. L(E ⊗ φ, s) = ½ Σ_β ε(β)·φ(β̄/β mod q)·β·Nβ^(−s) over odd β prime to n.
At φ = (·/n) the first line is the L line of (158) at n ≡ 1 mod 8 and the second at n ≡ 3 mod 8, where
ϑ_φ(τ/4) = Θ_n(w).

The proof, with the line of u ∈ (Z/n)*: m = ∏_{p ∤ u − 1} p, n' = n/m, x ≡ 0 mod 8 with x ≡ b(1 + u)/(1 − u) mod m,
𝔟 = mZ + n'(x + √−2)Z, z = n'(x + √−2)/m, and Θ(w) = Σ_{γ ∈ Z[√−2]} e(Nγ·w):

    Hecke    L = ½ Σ_u φ(u)·E(𝔟_u), E(𝔟) = Σ_{β ∈ 𝔟} w(β)/β̄, w = ε·(−1)^y or ε
    expand   (√2·m/π)·E(𝔟) = conj G(z),  G = Θ(z/8) − 2Θ(z/4) + 2Θ(z/2) or 2Θ(z/2) − Θ(z/8)
    Poisson  2^(3/4)·T_u = (n/m)·conj G(z), T_u = Σ_{k ≡ ul} e(k²τ − l²τ̄), or the same for T''_u at τ/4 with
             weights (−4/k)(−4/l) over odd k, l
    so       T_u = 2^(−1/4)·(n/π)·E(𝔟_u) at every line.

With the BSD constants, the torsion 2, c₂ = 2, c_p = 4 or 2 at p ≡ 1 or 3 mod 8, and the real period
Ω(E⁽⁻ⁿ⁾) = 2^(1/4)·π·θ₄(√−2)²/√n, the L line gives the modulus of the second line of (158).

Checks: each step at every line of 14 n, mixed lines included, at both lines and every class of b; each line
against PARI at every φ of n = 3, 11, 17, 19, 41 and 33; the constants of BSD.

Controls, counted at the lines where they predict a different value: the weights of the other line; x ≡ 4 mod 8
for x ≡ 0 in the expansion; the G of the other line in the Poisson step; θ_φ̄ for θ_φ against PARI.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/sqrt2lines.py
"""

import math

import cypari2
import mpmath as mp

import numpy as np

from hexcomposite import crt
from ringclass import hecke

R2 = math.sqrt(2)
PS = ([3], [11], [17], [19], [41], [43], [3, 11], [3, 17], [3, 19], [11, 17], [3, 41], [11, 19], [17, 41], [3, 11, 17])
PARI_PS = ([3], [11], [17], [19], [41], [3, 11])


def base(ps, res, mod):
    """n and b with b² ≡ −2 mod n², b ≡ res mod `mod`"""
    n = math.prod(ps)
    rs = []
    for p in ps:
        r = next(r for r in range(p) if (r * r + 2) % p == 0)
        rs.append((r - (r * r + 2) * pow(2 * r, -1, p * p)) % (p * p))
    b = crt([crt(rs, [p * p for p in ps]), res], [n * n, mod])
    assert (b * b + 2) % (n * n) == 0
    return n, b


def partial(n, b, four):
    """θ_r(τ), or ϑ_r(τ/4) = Σ_{k ≡ r, k odd} (−4/k)·e(k²τ/4), over r mod n"""
    k = np.arange(-12 * n - 1, 12 * n + 2, 2) if four else np.arange(-6 * n, 6 * n + 1)
    m = (8 if four else 2) * n * n
    ph = (k * k % m) * (b % m) % m
    t = np.exp(2j * np.pi * ph / m - 2 * np.pi * R2 * k.astype(float) ** 2 / m)
    if four:
        t = t * np.where(k % 4 == 1, 1, -1)
    out = np.zeros(n, complex)
    np.add.at(out, k % n, t)
    return out


def nrm(v):
    return v[0] * v[0] + 2 * v[1] * v[1]


def cx(v):
    return v[0] + v[1] * 1j * R2


def reduced(v1, v2):
    """a reduced basis of v1Z + v2Z in Z[√−2] coordinates, Im(v2/v1) > 0, by exact Gauss reduction"""
    while True:
        if nrm(v2) < nrm(v1):
            v1, v2 = v2, v1
        t = (2 * (v2[0] * v1[0] + 2 * v2[1] * v1[1]) + nrm(v1)) // (2 * nrm(v1))
        if t == 0:
            break
        v2 = (v2[0] - t * v1[0], v2[1] - t * v1[1])
    if v2[1] * v1[0] - v2[0] * v1[1] < 0:
        v2 = (-v2[0], -v2[1])
    return v1, v2


def eps(a, c):
    """ε(a + c√−2) for odd a"""
    return (1 if a % 8 in (1, 3) else -1) * (1 if c % 4 == 0 else -1)


def weight(four):
    return eps if four else (lambda a, c: eps(a, c) * (1 - 2 * (int(c) % 2)))


def eis(v1, v2, wt):
    """Σ_{β ∈ v1Z + v2Z, β odd} w(β)/β̄, Hecke-regularized, in a reduced basis"""
    v1, v2 = reduced(v1, v2)
    c = np.zeros((8, 8))
    for j in range(8):
        for k in range(8):
            a, cc = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            if a % 2:
                c[j, k] = wt(a, cc)
    return hecke(c, 8, cx(v2) / cx(v1)).conjugate() / cx(v1).conjugate()


def big_theta(w):
    """Θ(w) = Σ_{a, c} e((a² + 2c²)·w)"""
    r = int(math.sqrt(60 / (2 * math.pi * w.imag))) + 3
    a = np.arange(-r, r + 1)
    A, C = np.meshgrid(a, a)
    return complex(np.sum(np.exp(2j * np.pi * w * (A * A + 2 * C * C))))


def gser(z, four):
    if four:
        return 2 * big_theta(z / 2) - big_theta(z / 8)
    return big_theta(z / 8) - 2 * big_theta(z / 4) + 2 * big_theta(z / 2)


def line(ps, n, b, u, xres=0):
    """m, n', x and z of the line of u, with x ≡ xres mod 8"""
    m = math.prod(p for p in ps if (u - 1) % p)
    x = crt([b * (1 + u) * pow(1 - u, -1, m) % m, xres], [m, 8]) if m > 1 else xres
    return m, n // m, x, n // m * (x + 1j * R2) / m


def close(x, y):
    return abs(x - y) < 1e-8 * max(abs(x), abs(y), 1)


def steps(ps, four, res, mod):
    """the expansion, the Poisson sum and the per-line identity at every line"""
    n, b = base(ps, res, mod)
    t = partial(n, b, four)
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
        e = eis((m, 0), (n1 * x, n1), weight(four))
        e_ctl = eis((m, 0), (n1 * x, n1), weight(not four))
        _, _, _, z4 = line(ps, n, b, u, 4)
        g, g_ctl = gser(z, four), gser(z, not four)
        T = np.sum(t[u * idx % n] * t.conjugate())
        c["n"] += 1
        c["mixed"] += 1 < m < n
        c["exp"] += close(R2 * m / math.pi * e, g.conjugate())
        control("exp", R2 * m / math.pi * e, g.conjugate(), gser(z4, four).conjugate())
        c["poi"] += close(2 ** 0.75 * T, n / m * g.conjugate())
        control("poi", 2 ** 0.75 * T, n / m * g.conjugate(), n / m * g_ctl.conjugate())
        c["line"] += close(T, 2 ** -0.25 * n / math.pi * e)
        control("line", T, 2 ** -0.25 * n / math.pi * e, 2 ** -0.25 * n / math.pi * e_ctl)
        E[u] = e
    return n, b, c, t, E


def characters(ps):
    """the characters of (Z/n)* nontrivial at each p | n, as arrays over r mod n"""
    n = math.prod(ps)
    tabs = []
    for p in ps:
        g = next(g for g in range(2, p) if len({pow(g, j, p) for j in range(p - 1)}) == p - 1)
        ind = {pow(g, j, p): j for j in range(p - 1)}
        tabs.append(np.array([ind.get(r % p, -1) for r in range(n)]))
    for js in __import__("itertools").product(*(range(1, p - 1) for p in ps)):
        ch = np.ones(n, complex)
        for p, j, ind in zip(ps, js, tabs):
            ch = ch * np.where(ind >= 0, np.exp(2j * np.pi * j * ind / (p - 1)), 0)
        yield ch


def lattice(n, b, top):
    """odd β = a + c√−2 prime to n with Nβ ≤ top: Nβ, β, u = β̄/β mod q, a, c"""
    lim = math.isqrt(top) + 2
    A, C = np.meshgrid(np.arange(-lim, lim + 1), np.arange(-lim, lim + 1))
    A, C = A.ravel(), C.ravel()
    N = A * A + 2 * C * C
    ok = (A % 2 == 1) & (N <= top) & (np.gcd(N, n) == 1)
    A, C, N = A[ok], C[ok], N[ok]
    s = b % n
    u = np.array([(a - c * s) * pow(int(a + c * s), -1, n) % n for a, c in zip(A, C)])
    return N, A + 1j * R2 * C, u, A, C


def against_pari(pari, ps):
    """each line at every φ nontrivial at each p | n, against PARI"""
    n = math.prod(ps)
    c = dict(n=0, odd=0, ok=[0, 0], zero=[0, 0], hecke=[0, 0], ctl=0, cplx=0, feq=-999)
    top = int(20 * 16 * n)
    out = {}
    for i, four in enumerate((False, True)):
        _, b = base(ps, 0 if four else 1, 8 if four else 2)
        _, _, _, t, E = steps(ps, four, 0 if four else 1, 8 if four else 2)
        out[i] = (b, t, E, lattice(n, b, top))
    for ch in characters(ps):
        c["n"] += 1
        c["odd"] += ch[-1].real < 0
        for i, four in enumerate((False, True)):
            b, t, E, (N, beta, u, A, C) = out[i]
            wt = np.array([weight(four)(a, cc) for a, cc in zip(A, C)])
            a = np.zeros(top + 1)
            np.add.at(a, N, (beta * ch[u]).real * wt / 2)
            vec = pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]")
            best = None
            for root in (1, -1):
                ld = pari.lfuncreate([vec, 0, [0, 1], 2, 256 * n * n, root])
                feq = float(pari.lfuncheckfeq(ld))
                if best is None or feq < best[0]:
                    best = (feq, ld)
            c["feq"] = max(c["feq"], best[0])
            lv = float(pari.real(pari.lfun(best[1], 1)))
            val = math.pi * abs(np.sum(ch * t)) ** 2 / (2 ** 0.75 * n)
            hk = sum(ch[k] * v for k, v in E.items()) / 2
            c["ok"][i] += close(lv, val)
            c["zero"][i] += abs(lv) < 1e-9 and abs(val) < 1e-9
            c["hecke"][i] += close(hk, lv)
            if np.abs(ch.imag).max() > 1e-9 and abs(val) > 1e-9:
                c["cplx"] += 1
                c["ctl"] += close(lv, math.pi * abs(np.sum(ch.conjugate() * t)) ** 2 / (2 ** 0.75 * n))
    return n, c


def constants(pari):
    """torsion, c₂, c_p and Ω(E⁽⁻ⁿ⁾)·√n against 2^(1/4)·π·θ₄(√−2)², and the singular modulus"""
    mp.mp.dps = 40
    th4 = mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(2)))
    target = mp.mpf(2) ** 0.25 * mp.pi * th4 ** 2
    k = mp.sqrt(2) - 1
    sing = abs(mp.ellipk(1 - k * k) / mp.ellipk(k * k) - mp.sqrt(2)) < mp.mpf(10) ** -30
    legendre = abs(th4 ** 2 - mp.sqrt(1 - k * k) * 2 * mp.ellipk(k * k) / mp.pi) < mp.mpf(10) ** -30
    c = dict(n=0, tors=0, c2=0, cp=0, period=0)
    for n in range(1, 400, 2):
        fs = [int(q) for q in pari.factor(n)[0]] if n > 1 else []
        if any(q % 8 not in (1, 3) for q in fs) or any(n % (q * q) == 0 for q in fs):
            continue
        E = pari.ellinit([0, -4 * n, 0, 2 * n * n, 0])
        c["n"] += 1
        c["tors"] += int(pari.elltors(E)[0]) == 2
        c["c2"] += int(pari.elllocalred(E, 2)[3]) == 2
        c["cp"] += all(int(pari.elllocalred(E, q)[3]) == (4 if q % 8 == 1 else 2) for q in fs)
        om = 2 * mp.mpf(str(pari.real(E.omega()[0])))
        c["period"] += abs(om * mp.sqrt(n) - target) < mp.mpf(10) ** -25
    return sing, legendre, c


def main():
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(40)
    for ps in PARI_PS:
        n, c = against_pari(pari, ps)
        print(f"n = {n}: {c['n']} characters nontrivial at each prime ({c['odd']} odd); E⁽⁻¹⁾ ⊗ φ at τ, b odd: "
              f"{c['ok'][0]} of {c['n']} ({c['zero'][0]} with both sides 0), Hecke step at {c['hecke'][0]}; "
              f"E ⊗ φ at τ/4, b ≡ 0 mod 8: {c['ok'][1]} of {c['n']} ({c['zero'][1]} with both sides 0), Hecke step "
              f"at {c['hecke'][1]}; worst functional equation 2^{c['feq']:.0f}; θ_φ̄ (control) at {c['ctl']} of "
              f"{c['cplx']}", flush=True)
    for ps in PS:
        name = f"{math.prod(ps)} = {'·'.join(map(str, ps))}" if len(ps) > 1 else str(ps[0])
        for four, res, mod, nm in ((False, 1, 2, "T, b odd"), (True, 0, 8, "T'', b ≡ 0 mod 8"),
                                   (True, 1, 2, "T'', b odd")):
            n, b, c, _, _ = steps(ps, four, res, mod)
            print(f"n = {name}, {nm}: {c['n']} lines ({c['mixed']} mixed); expansions at {c['exp']}, with x ≡ 4 "
                  f"mod 8 (control) at {c['exp_ctl']} of {c['exp_lines']}; Poisson sums at {c['poi']}, with the other "
                  f"G (control) at {c['poi_ctl']} of {c['poi_lines']}; per-line identities at {c['line']}, with the "
                  f"other weights (control) at {c['line_ctl']} of {c['line_lines']}", flush=True)
    sing, legendre, c = constants(pari)
    print(f"K'/K = √2 at k = √2 − 1: {sing}; θ₄(i√2)² = k'·2K/π: {legendre}; at the {c['n']} n < 400: torsion 2 at "
          f"{c['tors']}, c₂ = 2 at {c['c2']}, c_p = 4 or 2 at {c['cp']}, Ω(E⁽⁻ⁿ⁾)·√n = 2^(1/4)·π·θ₄(√−2)² at "
          f"{c['period']}")


if __name__ == "__main__":
    main()
