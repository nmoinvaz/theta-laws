"""A search for lines of (177) for the twists of E by −4, 8 and −8, at d = 11 and 19. It finds none.

E^(D) ⊗ φ for D = −1, 2, −2 has the Hecke character ε(β) χ(Nβ) β, χ = χ₋₄, χ₈, χ₋₈, and its L-value at 1 is
½ Σ_u φ(u) E_D(𝔟_u) over the lines of (177), with E_D(𝔟) = Σ_{β ∈ 𝔟} ε(β) χ(Nβ)/β̄. A one-theta line would make
n (E_D(𝔟_u) ± E_D(𝔟_{−u})) a fixed combination of the sums F_rs(u) = Σ_{k ≡ ul (n), k ≡ r, l ≡ s (8)} e(k²τ − l²τ̄)
at one τ = (b + jn² + √−d)/(2^e n²), for every line of every n. Each τ with 1 ≤ e ≤ 8 is fit by least squares in the
64 coefficients, which covers every weight on k mod 8 and every sum of such squares.

Checks: ½ Σ_u (u/n) E_D(𝔟_u) = L(E^(D) ⊗ (·/n), 1) against PARI's twist by n* or 4Dn*, at each n, so the lines
are those of the twists. Control: at D = 1, (177) itself, the fit is exact at e = 4 for the odd part.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/inerttwists.py
"""

import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import inert2lines as I  # noqa: E402

CHI = {1: lambda N: 1, -1: lambda N: (0, 1, 0, -1)[N % 4], 2: lambda N: (0, 1, 0, -1, 0, -1, 0, 1)[N % 8],
       -2: lambda N: (0, 1, 0, 1, 0, -1, 0, -1)[N % 8]}
SETS = {11: ([3, 5], [23], [31], [37], [47]), 19: ([5, 7], [11], [17], [23], [43])}
NAME = {1: "E (control)", -1: "E⁽⁻¹⁾", 2: "E⁽²⁾", -2: "E⁽⁻²⁾"}


def eis(v1, v2, d, D):
    """Σ_{β ∈ v1Z + v2Z} ε(β) χ_D(Nβ)/β̄, Hecke-regularized, on a grid mod 8d"""
    v1, v2 = I.reduced(v1, v2, d)
    M = 8 * d
    c = np.zeros((M, M))
    for j in range(M):
        for k in range(M):
            a, cc = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            N = (a * a + d * cc * cc) // 4
            if N % 2 or D == 1:
                c[j, k] = I.leg(2 * a, d) * CHI[D](N)
    return I.hecke(c, M, I.cx(v2, d) / I.cx(v1, d)).conjugate() / I.cx(v1, d).conjugate()


def classes(n, b, d, e):
    """Σ_{k ≡ ρ (n), k ≡ r (8)} e(k²τ) at τ = (b + √−d)/(2^e n²), as an 8 × n array"""
    md = (2 ** e) * n * n
    top = int(n * 2 ** (e / 2) * math.sqrt(45 / (2 * math.pi * math.sqrt(d)))) + 6
    k = np.arange(-top, top + 1)
    ph = (k * k % md) * (b % md) % md
    t = np.exp(2j * np.pi * ph / md - 2 * np.pi * math.sqrt(d) * k.astype(float) ** 2 / md)
    out = np.zeros((8, n), complex)
    np.add.at(out, (k % 8, k % n), t)
    return out


def search(job):
    d, D = job
    pari = cypari2.Pari()
    e0 = I.curve(pari, d)[0]
    data, pari_ok = [], 0
    for ps in SETS[d]:
        n, b0 = I.base(ps, d)
        E = {}
        for u in (u for u in range(1, n) if math.gcd(u, n) == 1):
            m, n1, x, _ = I.line(ps, n, b0, u, d)
            E[u] = eis((2 * m, 0), (n1 * x, n1), d, D)
        star = n if n % 4 == 1 else -n
        lv = float(pari.ellL1(pari.elltwist(e0, (4 if D != 1 else 1) * D * star)))
        pari_ok += I.close(sum(int(pari.kronecker(u, n)) * v for u, v in E.items()) / 2, lv)
        data.append((n, b0, E))
    out = {}
    for sgn in (1, -1):
        best = []
        for e in range(1, 9):
            for j in range(max(1, 2 ** (e - 4))):
                A, y = [], []
                for n, b0, E in data:
                    t = classes(n, b0 + n * n * j, d, e)
                    idx = np.arange(n)
                    for u, ev in E.items():
                        A.append((t[:, u * idx % n] @ t.conjugate().T).ravel())
                        y.append(n * (ev + sgn * E[n - u]))
                A, y = np.array(A), np.array(y)
                sol, *_ = np.linalg.lstsq(A, y, rcond=None)
                res = np.abs(A @ sol - y).max() / np.abs(y).max()
                sv = np.linalg.svd(sol.reshape(8, 8), compute_uv=False)
                best.append((res, e, j, sv[1] / sv[0]))
        best.sort()
        out[sgn] = (len(y), best[0], sum(r < 1e-9 for r, *_ in best), len(best))
    return d, D, out, pari_ok


def main():
    jobs = [(d, D) for d in SETS for D in (1, -1, 2, -2)]
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for d, D, out, pari_ok in pool.imap(search, jobs):
            print(f"d = {d}, {NAME[D]}: the lines give L at (·/n) at {pari_ok} of {len(SETS[d])} n", flush=True)
            for sgn, (lines, (res, e, j, rank), fits, total) in out.items():
                part = "E_D(𝔟_u) + E_D(𝔟_(−u))" if sgn > 0 else "E_D(𝔟_u) − E_D(𝔟_(−u))"
                print(f"d = {d}, {NAME[D]}, {part}: {lines} lines; exact at {fits} of {total} τ; best at e = {e}, "
                      f"j = {j}, residual {res:.1e}, σ₂/σ₁ = {rank:.1e}", flush=True)


if __name__ == "__main__":
    main()
