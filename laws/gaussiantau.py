"""The θ(τ_N) form of (178) at even characters, and each step of its proof.

At every N built from primes ≡ 1 mod 4, b even with b² ≡ −1 mod N², τ_N = (b + i)/(2N²) and Φ an even primitive
character mod N,

    L(E₀ ⊗ Φ, 1) = π|θ_Φ(τ_N)|²/(4√2 N),    E₀: y² = x³ − x.

Proof, per line u with the lines of (180): i𝔟_u = 𝔟_{−u}, so E₀(𝔟_u) + E₀(𝔟_{−u}) = E_w(𝔟_u) with the weight
w(β) = [β primary] + i[iβ primary]. Its expansion is (4m/π) E_w(𝔟) = conj(Θ(z/2) − iχ₋₄(A₀) Θ_odd(z/4)), with
Θ_odd the part of Θ at odd norms. The Poisson sum over all k ≡ ul at τ_N gives T_u = (N/(√2 m)) times the same
conjugate, so T_u = (2√2 N/π)(E₀(𝔟_u) + E₀(𝔟_{−u})), and summing against Φ gives the law at even Φ.

Checks, at every line of 13 N, 5 of them with a square factor: i𝔟_u = 𝔟_{−u}, the paired sum, the expansion, the Poisson
sum and the per-line identity; the law against PARI at every even primitive Φ of 4 prime powers N.

Controls, counted where they predict a different value: +iχ₋₄(A₀) for −iχ₋₄(A₀) in the expansion and the Poisson
sum, 2E₀(𝔟_u) for E₀(𝔟_u) + E₀(𝔟_{−u}) in the per-line identity, and θ_Φ̄ for θ_Φ against PARI.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/gaussiantau.py
"""

import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import gaussianlines as G  # noqa: E402
from powerlines import base, cut, first  # noqa: E402
from sqrt2lines import close  # noqa: E402
from sqrt7conductors import characters, factor  # noqa: E402
from sqrt7lines import lseries  # noqa: E402

STEPS = ("5", "13", "17", "29", "37", "5 13", "5 17", "13 17", "5^2", "5^3", "13^2", "5^2 13", "17^2")
PARI_N = ("5^2", "5^3", "13^2", "17^2")


def chi4(a):
    return (0, 1, 0, -1)[a % 4]


def wcomb(a, c):
    """[a + ci primary] + i[i(a + ci) primary]"""
    prim = G.weight(0)
    return prim(a, c) + 1j * prim(-c, a)


def odd_part(v):
    """Σ over γ = p + qi of odd norm of e(N(γ)v)"""
    r = int(math.sqrt(45 / (2 * math.pi * v.imag))) + 3
    k = np.arange(-r, r + 1)
    s = np.exp(2j * np.pi * v * k.astype(float) ** 2)
    return complex(2 * s[k % 2 == 1].sum() * s[k % 2 == 0].sum())


def lines(fac):
    """N, b odd, b even, and per line u: m, n', A₀, z"""
    N, bo = base(fac, 1, 1, 2)
    _, be = base(fac, 1, 0, 2)
    out = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, _ = cut(N, u)
        a0 = first(N, u, bo * (1 + u), 1, 2)
        out[u % N] = (m, n1, a0, (a0 + n1 * 1j) / m)
    return N, bo, be, out


def in_lattice(a, c, m, n1, a0):
    return c % n1 == 0 and (a - (c // n1) * a0) % m == 0


def steps(spec):
    fac = factor(spec)
    N, bo, be, ln = lines(fac)
    t = G.sums(N, (bo, be))["tn"]
    idx = np.arange(N)
    c = dict(n=0, mixed=0, rot=0, pair=0)
    for key in ("exp", "poi", "line"):
        c[key], c[key + "_ctl"], c[key + "_lines"] = 0, 0, 0
    E0 = {u: G.eis((m, 0), (a0, n1), G.weight(0)) for u, (m, n1, a0, _) in ln.items()}

    def control(key, lhs, good, bad):
        c[key] += close(lhs, good)
        if not close(good, bad):
            c[key + "_lines"] += 1
            c[key + "_ctl"] += close(lhs, bad)

    for u, (m, n1, a0, z) in ln.items():
        mm, nn, aa, _ = ln[(-u) % N]
        c["n"] += 1
        c["mixed"] += 1 < m < N
        c["rot"] += (in_lattice(0, m, mm, nn, aa) and in_lattice(-n1, a0, mm, nn, aa)
                     and in_lattice(0, -mm, m, n1, a0) and in_lattice(nn, -aa, m, n1, a0))
        ew = G.eis((m, 0), (a0, n1), wcomb)
        c["pair"] += close(ew, E0[u] + E0[(-u) % N])
        good = (G.theta(z / 2) - 1j * chi4(a0) * odd_part(z / 4)).conjugate()
        bad = (G.theta(z / 2) + 1j * chi4(a0) * odd_part(z / 4)).conjugate()
        control("exp", 4 * m / math.pi * ew, good, bad)
        T = np.sum(t[u * idx % N] * t.conjugate())
        k = N / (math.sqrt(2) * m)
        control("poi", T, k * good, k * bad)
        k = 2 * math.sqrt(2) * N / math.pi
        control("line", T, k * (E0[u] + E0[(-u) % N]), k * 2 * E0[u])
    return spec, N, c


def against_pari(spec):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(40)
    fac = factor(spec)
    N, bo, be, _ = lines(fac)
    t = G.sums(N, (bo, be))["tn"]
    top = 40 * 32 * N
    Nb, beta, u, _ = G.lattice(N, bo, top)
    c = dict(n=0, ok=0, zero=0, ctl=0, cplx=0, feq=-999)
    for ch in characters(fac):
        if ch[-1].real < 0:
            continue
        c["n"] += 1
        a = np.zeros(top + 1, complex)
        np.add.at(a, Nb, beta * ch[u])
        lv, feq = lseries(pari, a.real, 32 * N * N)
        c["feq"] = max(c["feq"], feq)
        val = math.pi * abs(np.sum(ch * t)) ** 2 / (4 * math.sqrt(2) * N)
        c["ok"] += close(lv, val)
        c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
        bar = math.pi * abs(np.sum(ch.conjugate() * t)) ** 2 / (4 * math.sqrt(2) * N)
        if not close(bar, val):
            c["cplx"] += 1
            c["ctl"] += close(lv, bar)
    return spec, N, c


def main():
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for spec, N, c in pool.imap(steps, STEPS):
            print(f"N = {N} = {spec}: {c['n']} lines ({c['mixed']} mixed); i𝔟_u = 𝔟_(−u) at {c['rot']}; "
                  f"E_w = E₀(𝔟_u) + E₀(𝔟_(−u)) at {c['pair']}; expansions at {c['exp']}, with +iχ₋₄(A₀) (control) at "
                  f"{c['exp_ctl']} of {c['exp_lines']}; Poisson sums at {c['poi']}, with +iχ₋₄(A₀) (control) at "
                  f"{c['poi_ctl']} of {c['poi_lines']}; per-line identities at {c['line']}, with 2E₀(𝔟_u) (control) "
                  f"at {c['line_ctl']} of {c['line_lines']}", flush=True)
        for spec, N, c in pool.imap(against_pari, PARI_N):
            print(f"N = {N} = {spec}: {c['n']} even primitive Φ; π|θ_Φ(τ_N)|²/(4√2 N) = L(E₀ ⊗ Φ, 1) at {c['ok']} "
                  f"({c['zero']} with both sides 0); worst functional equation 2^{c['feq']:.0f}; θ_Φ̄ (control) at "
                  f"{c['ctl']} of {c['cplx']}", flush=True)


if __name__ == "__main__":
    main()
