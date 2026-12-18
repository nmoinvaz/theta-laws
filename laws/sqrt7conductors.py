"""Law (179), the L line of (176) at every conductor N prime to 7, and each step of its proof.

Let N be prime to 7 with every odd prime split in K = Q(√−7), so 2 may divide N. Let b² ≡ −7 mod 16N²,
τ = (b + √−7)/(8N²), and q the ideal of O_K with O_K/q = Z/N, √−7 ↦ b. For a primitive character Φ of (Z/N)*,
with θ_Φ(τ) = Σ_k Φ(k)·e(k²τ):

    L(E ⊗ Φ, 1) = π·|θ_Φ(τ)|²/(28^(1/4)·N)

E is 49a1 with Hecke character ε(β)·β, ε((a + c√−7)/2) = (a/7), and L(E ⊗ Φ, s) = ½ Σ_β ε(β)·Φ(β̄/β mod q)·β·Nβ^(−s)
over β prime to N. At odd squarefree N this is (176). At a real Φ = (D/·), D a fundamental discriminant,
L(E ⊗ Φ, 1) = L(E⁽ᴰ⁾, 1), so the twists of 49a1 by −4, 8 and −8 are the lines of conductor 4 and 8.

The proof, with the line of u ∈ (Z/N)*: n' = gcd(u − 1, N), m = N/n', v = (u − 1)/n', A₀ with 7 | A₀,
A₀ ≡ n' mod 2 and A₀·v ≡ −b(1 + u) mod m, and mod 2m when m is even; 𝔟 = mZ + (A₀ + n'√−7)/2·Z,
z = (A₀ + n'√−7)/(2m), Θ(w) = Σ_{γ ∈ O_K} e(Nγ·w):

    lines    𝔟_u = {β : β̄ ≡ uβ mod q}, of index N
    Hecke    L = ½ Σ_u Φ(u)·E(𝔟_u), E(𝔟) = Σ_{β ∈ 𝔟} ε(β)/β̄
    expand   (√7·m/(2π))·E(𝔟) = conj Θ(z/7)
    Poisson  T_u = (√2/7^(1/4))·(N/m)·conj Θ(z/7), T_u = Σ_{k ≡ ul mod N} e(k²τ − l²τ̄)
    so       T_u = (7^(1/4)/√2)·(N/π)·E(𝔟_u) at every line.

Checks: the line set against the lattice, the expansion, the Poisson sum and the per-line identity at every line
of 22 N, at both 2-adic roots b; the line against PARI at every primitive Φ of 13 N; at the real Φ, against
L(E⁽ᴰ⁾, 1) of PARI's twist of 49a1, at every even fundamental discriminant D below 1,600 built from split primes.

Controls, counted where they predict a different value: the line set with −b at 2 (the other prime over 2);
at the lines where an odd prime divides gcd(m, n'), (176)'s lattice shape mZ + n'(x + √−7)/2·Z, which needs
n' | A₀; A₀ + 2m for A₀ in the expansion; Θ for conj Θ in the Poisson sum; ε = 1 in the per-line identity;
θ_Φ̄ for θ_Φ, and θ_Φ with −b at 2, against PARI.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/sqrt7conductors.py
"""

import cmath
import itertools
import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hexcomposite import crt  # noqa: E402
from sqrt2lines import close  # noqa: E402
from sqrt7lines import S7, big_theta, eis, leg7, lseries, partial  # noqa: E402

STEPS = ("2^3", "2^4", "2^5", "2^6", "2^2 11", "2^3 11", "2^4 11", "2^5 11", "2^2 23", "2^3 23", "2^4 23", "11^2",
         "23^2", "11^3", "2^2 11^2", "2^3 11^2", "2^2 11 23", "2^3 29", "11 23", "29^2", "2^2 37", "2^3 11 23")
PARI_N = ("2^3", "2^4", "2^5", "2^2 11", "2^3 11", "2^4 11", "2^5 11", "11^2", "2^3 23", "2^2 11^2", "2^2 23",
          "23^2", "2^3 29")


def factor(t):
    """"2^3 11" as {2: 3, 11: 1}"""
    out = {}
    for x in t.split():
        p, _, e = x.partition("^")
        out[int(p)] = int(e or 1)
    return out


def root2(e, sign):
    """r² ≡ −7 mod 2^e, r ≡ 3 mod 4 at sign 1 and r ≡ 1 mod 4 at sign −1"""
    r = 1
    for k in range(3, e):
        if (r * r + 7) % (1 << (k + 1)):
            r += 1 << (k - 1)
    r %= 1 << e
    if (r % 4 == 3) != (sign == 1):
        r = (1 << e) - r
    assert (r * r + 7) % (1 << e) == 0
    return r


def rootp(p, e):
    """r² ≡ −7 mod p^e, by Hensel"""
    r = next(r for r in range(p) if (r * r + 7) % p == 0)
    m = p
    while m < p ** e:
        m *= p
        r = (r - (r * r + 7) * pow(2 * r, -1, m)) % m
    return r


def base(fac, sign=1):
    """N and b with b² ≡ −7 mod 16N²"""
    N = math.prod(p ** e for p, e in fac.items())
    a = fac.get(2, 0)
    rs = [root2(2 * a + 4, sign)] + [rootp(p, 2 * e) for p, e in fac.items() if p != 2]
    ms = [1 << (2 * a + 4)] + [p ** (2 * e) for p, e in fac.items() if p != 2]
    b = crt(rs, ms)
    assert (b * b + 7) % (16 * N * N) == 0
    return N, b


def flip2(fac, b):
    """b with −b at 2: the other prime over 2"""
    a = fac.get(2, 0)
    N = math.prod(p ** e for p, e in fac.items())
    odd = N >> a
    return crt([(-b) % (1 << (2 * a + 4)), b % (odd * odd)], [1 << (2 * a + 4), odd * odd])


def prim(p, e):
    """the primitive characters mod p^e, as arrays over Z/p^e"""
    M = p ** e
    units = [r for r in range(M) if r % p]
    if p == 2:
        h = M // 4
        out = []
        for s in (0, 1):
            for t in range(h):
                if e > 2 and t % 2 == 0 or e == 2 and s == 0:
                    continue
                v = np.zeros(M, complex)
                for e1 in (0, 1):
                    for e2 in range(h):
                        v[pow(-1, e1, M) * pow(5, e2, M) % M] = (-1) ** (s * e1) * cmath.exp(2j * math.pi * t * e2 / h)
                out.append(v)
        return out
    order = (p - 1) * p ** (e - 1)
    g = next(g for g in range(2, M) if g % p and len({pow(g, j, M) for j in range(order)}) == order)
    out = []
    for t in range(order):
        if (t % p == 0) if e > 1 else t == 0:
            continue
        v = np.zeros(M, complex)
        x = 1
        for j in range(order):
            v[x] = cmath.exp(2j * math.pi * t * j / order)
            x = x * g % M
        out.append(v)
    assert len(out) == len(units) - (len(units) // p if e > 1 else 1)
    return out


def characters(fac):
    """the primitive characters mod N, as arrays over Z/N"""
    N = math.prod(p ** e for p, e in fac.items())
    r = np.arange(N)
    for combo in itertools.product(*[prim(p, e) for p, e in fac.items()]):
        ch = np.ones(N, complex)
        for (p, e), v in zip(fac.items(), combo):
            ch = ch * v[r % p ** e]
        yield ch


def line(N, b, u, shift=0):
    """n', m, A₀ and z of the line of u, or A₀ + 2m·shift"""
    n1 = math.gcd(u - 1, N)
    m = N // n1
    if m == 1:
        a0 = crt([n1 % 2, 0], [2, 7])
    else:
        v = (u - 1) // n1
        if m % 2:
            a0 = crt([-b * (1 + u) * pow(v, -1, m) % m, n1 % 2, 0], [m, 2, 7])
        else:
            a0 = crt([-b * (1 + u) * pow(v, -1, 2 * m) % (2 * m), 0], [2 * m, 7])
    a0 += 2 * m * shift
    return n1, m, a0, (a0 + n1 * 1j * S7) / (2 * m)


def members(N, b, u, n1, m, a0):
    """mismatches between {β : β̄ ≡ uβ mod q} and mZ + (A₀ + n'√−7)/2·Z over a period of N·O, and the line set"""
    A, C = np.meshgrid(np.arange(2 * N, dtype=np.int64), np.arange(N, dtype=np.int64))
    A, C = A.ravel(), C.ravel()
    ok = (A - C) % 2 == 0
    A, C = A[ok], C[ok]
    br = b % (2 * N)
    in_line = (A * (1 - u) - C * br % (2 * N) * (1 + u)) % (2 * N) == 0
    in_lat = (C % n1 == 0) & ((A - (C // n1) * (a0 % (2 * m))) % (2 * m) == 0)
    return int(np.sum(in_line != in_lat)), in_line


def steps(fac, sign):
    """membership, expansion, Poisson sum and per-line identity at every line of N"""
    N, b = base(fac, sign)
    t = partial(N, b)
    idx = np.arange(N)
    c = dict(n=0, mixed=0, mem=0, exp=0, poi=0, line=0, gcd=0, shape=0, flip=0, flip_n=0)
    for key in ("exp", "poi", "line"):
        c[key + "_ctl"], c[key + "_lines"] = 0, 0

    def control(key, lhs, good, bad):
        if not close(good, bad):
            c[key + "_lines"] += 1
            c[key + "_ctl"] += close(lhs, bad)

    bf = flip2(fac, b)
    E = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, a0, z = line(N, b, u)
        bad, in_line = members(N, b, u, n1, m, a0)
        c["n"] += 1
        c["mixed"] += 1 < m < N
        c["mem"] += bad == 0
        g = math.gcd(m, n1)
        while g % 2 == 0:
            g //= 2
        if g > 1:
            c["gcd"] += 1
            c["shape"] += a0 % g == 0
        if 2 in fac:
            bad_f, in_flip = members(N, bf, u, n1, m, a0)
            if not np.array_equal(in_flip, in_line):
                c["flip_n"] += 1
                c["flip"] += bad_f == 0
        e = eis((2 * m, 0), (a0, n1), leg7)
        e_ctl = eis((2 * m, 0), (a0, n1), lambda a: 1)
        g = big_theta(z / 7)
        T = np.sum(t[u * idx % N] * t.conjugate())
        lhs = S7 * m / (2 * math.pi) * e
        c["exp"] += close(lhs, g.conjugate())
        control("exp", lhs, g.conjugate(), big_theta(line(N, b, u, 1)[3] / 7).conjugate())
        k = 2 ** 0.5 / 7 ** 0.25 * N / m
        c["poi"] += close(T, k * g.conjugate())
        control("poi", T, k * g.conjugate(), k * g)
        k = 7 ** 0.25 / 2 ** 0.5 * N / math.pi
        c["line"] += close(T, k * e)
        control("line", T, k * e, k * e_ctl)
        E[u % N] = e
    return N, b, c, t, E


def lattice(N, b, top):
    """β = (a + c√−7)/2 prime to 7N with Nβ ≤ top: Nβ, β, u = β̄/β mod q, a"""
    lim = math.isqrt(4 * top) + 2
    A, C = np.meshgrid(np.arange(-lim, lim + 1), np.arange(-lim, lim + 1))
    A, C = A.ravel(), C.ravel()
    ok = (A - C) % 2 == 0
    A, C = A[ok], C[ok]
    Nb = (A * A + 7 * C * C) // 4
    ok = (Nb > 0) & (Nb <= top) & (np.gcd(Nb, 7 * N) == 1)
    A, C, Nb = A[ok], C[ok], Nb[ok]
    s = b % (2 * N)
    u = np.array([((x - y * s) // 2) % N * pow(int(((x + y * s) // 2) % N), -1, N) % N for x, y in zip(A, C)])
    return Nb, (A + 1j * S7 * C) / 2, u, A


def against_pari(fac):
    """the line at every primitive Φ mod N, against PARI"""
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    N, b, _, t, E = steps(fac, 1)
    bf = flip2(fac, b)
    tf = partial(N, bf)
    c = dict(n=0, odd=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, flip=0, flip_n=0, feq=-999)
    top = int(25 * 7 * N) + 50
    Nb, beta, u, A = lattice(N, b, top)
    wt = np.array([leg7(int(a)) for a in A])
    for ch in characters(fac):
        c["n"] += 1
        c["odd"] += ch[-1].real < 0
        a = np.zeros(top + 1)
        np.add.at(a, Nb, (beta * ch[u]).real * wt / 2)
        lv, feq = lseries(pari, a, 49 * N * N)
        c["feq"] = max(c["feq"], feq)
        val = math.pi * abs(np.sum(ch * t)) ** 2 / (28 ** 0.25 * N)
        c["ok"] += close(lv, val)
        c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
        c["hecke"] += close(sum(ch[k] * v for k, v in E.items()) / 2, lv)
        bar = math.pi * abs(np.sum(ch.conjugate() * t)) ** 2 / (28 ** 0.25 * N)
        if not close(bar, val):
            c["cplx"] += 1
            c["ctl"] += close(lv, bar)
        flp = math.pi * abs(np.sum(ch * tf)) ** 2 / (28 ** 0.25 * N)
        if not close(flp, val):
            c["flip_n"] += 1
            c["flip"] += close(lv, flp)
    return N, c


def twists():
    """at Φ = (D/·): π·θ_D(τ)²/(28^(1/4)·D) against L(E⁽ᴰ⁾, 1), D even, from PARI's twist of 49a1"""
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    e = pari.ellinit([1, -1, 0, -2, -1])
    out = []
    for d in range(2, 400):
        if not pari.issquarefree(d) or d % 4 == 1 or d % 7 == 0:
            continue
        ps = [int(p) for p in pari.factor(d)[0]]
        if any(p != 2 and (p % 7) not in (1, 2, 4) for p in ps):
            continue
        D = d if d % 4 == 1 else 4 * d
        fac = {2: 3 if d % 2 == 0 else 2, **{p: 1 for p in ps if p != 2}}
        N, b = base(fac)
        assert N == D
        t = partial(D, b)
        kr = np.array([int(pari.kronecker(D, r)) for r in range(D)])
        val = math.pi * abs(np.sum(kr * t)) ** 2 / (28 ** 0.25 * D)
        lv = float(pari.ellL1(pari.elltwist(e, D)))
        out.append((D, close(lv, val), abs(lv) < 1e-9))
    return out


def run_steps(args):
    fac, sign = args
    return fac, sign, steps(fac, sign)[2]


def main():
    work = [(factor(t), s) for t in STEPS for s in (1, -1)]
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for fac, sign, c in pool.imap(run_steps, work):
            N = math.prod(p ** e for p, e in fac.items())
            name = " · ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in fac.items())
            flip = (f"; with −b at 2 (control) at {c['flip']} of {c['flip_n']}" if 2 in fac else "")
            print(f"N = {N} = {name}, b ≡ {'3' if sign == 1 else '1'} mod 4: {c['n']} lines ({c['mixed']} mixed, "
                  f"{c['gcd']} with an odd prime in gcd(m, n')); line = lattice at {c['mem']}{flip}; (176)'s "
                  f"shape at {c['shape']} of {c['gcd']}; expansions at {c['exp']}, with A₀ + 2m (control) at "
                  f"{c['exp_ctl']} of {c['exp_lines']}; Poisson sums at {c['poi']}, with Θ for conj Θ (control) at "
                  f"{c['poi_ctl']} of {c['poi_lines']}; per-line identities at {c['line']}, with ε = 1 (control) at "
                  f"{c['line_ctl']} of {c['line_lines']}", flush=True)
        for N, c in pool.imap(against_pari, [factor(t) for t in PARI_N]):
            print(f"N = {N}: {c['n']} primitive characters ({c['odd']} odd); the line at {c['ok']} ({c['zero']} with "
                  f"both sides 0), the Hecke step at {c['hecke']}; worst functional equation 2^{c['feq']:.0f}; θ_Φ̄ "
                  f"(control) at {c['ctl']} of {c['cplx']}; −b at 2 (control) at {c['flip']} of {c['flip_n']}",
                  flush=True)
    out = twists()
    print(f"Φ = (D/·) against L(E⁽ᴰ⁾, 1) of PARI's twist of 49a1, at the {len(out)} even fundamental discriminants "
          f"D < 1,600 built from split primes, D = {', '.join(str(D) for D, _, _ in out)}: "
          f"{sum(ok for _, ok, _ in out)} of {len(out)} ({sum(z for _, _, z in out)} with L = 0)")


if __name__ == "__main__":
    main()
