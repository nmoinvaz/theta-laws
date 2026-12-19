"""A wider search for lines of (177) for the twists of E by −4, 8 and −8 at d = 11, across several CM points at once.
It finds none.

inerttwists.py fits each line at one τ. Here n·(E_D(𝔟_u) ± E_D(𝔟_(−u))) is fit, at every line of the split primes
below 520 and their products below 200, by a bilinear form in the partial theta sums

    A_(e,r)(ρ) = Σ_(k ≡ ρ (n), k ≡ r (mod M)) e(k²τ_e),    τ_e = (c + √−d)/(2^e·n²),

over several levels e at once, with c ≡ b mod n² and c fixed mod 256: c odd holds the point of (177) at e = 4, c even
other CM points of K. The sign is that of the parity of the twist with L ≠ 0: φ even at −4 and −8, odd at 8.

Control: at D = 1, (177) itself, the three families that hold its point, at e = 4 directly or by a translation
of c by an odd multiple of n², fit to 1e-14; the families at e = 6 and 7 alone do not.

It then fits each line (√d·m/2π)·E_D(𝔟) alone by the norm-form thetas of O_K split by class mod 8·O_K,
Σ_(γ ≡ δ mod 8) e(N(γ)·w) at w = z/(2^j·d), −2 ≤ j ≤ 6, conjugated. At D = 1 the line is conj Θ(z/d) by (177).

usage: uv run --with numpy --with mpmath --with cypari2 python laws/inerttwists_wide.py
"""

import math
import multiprocessing as mp_
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import inert2lines as I  # noqa: E402
from common import isprime, jacobi  # noqa: E402
from hexcomposite import crt  # noqa: E402
from inerttwists import NAME, eis  # noqa: E402

D_ = 11
LONE_TOP = 260
JS = range(-2, 7)
TWISTS = ((1, -1), (-1, 1), (2, -1), (-2, 1))
FAMILIES = (
    ("c odd, e = 0 to 8, odd k mod 8", 1, [(e, 8) for e in range(9)], True),
    ("c odd, e = 6, odd k mod 32", 1, [(6, 32)], True),
    ("c odd, e = 7, odd k mod 64", 1, [(7, 64)], True),
    ("c even, e = 0 to 6, k mod 8", 0, [(e, 8) for e in range(7)], False),
    ("c even, e = 4 to 6, k mod 16", 0, [(e, 16) for e in (4, 5, 6)], False),
)


def atoms(n, c, d, spec, odd):
    out = []
    for e, mod in spec:
        md = (2 ** e) * n * n
        top = int(n * 2 ** (e / 2) * math.sqrt(45 / (2 * math.pi * math.sqrt(d)))) + 6
        k = np.arange(-top, top + 1)
        ph = np.array([x * x * c % md for x in k.tolist()], dtype=float)
        t = np.exp(2j * np.pi * ph / md - 2 * np.pi * math.sqrt(d) * k.astype(float) ** 2 / md)
        for r in range(1 if odd else 0, mod, 2 if odd else 1):
            a = np.zeros(n, complex)
            sel = k % mod == r
            np.add.at(a, k[sel] % n, t[sel])
            out.append(a)
    return np.array(out)


def coset_thetas(w, d):
    r = int(math.sqrt(240 / (2 * math.pi * w.imag))) + 3
    x = np.arange(-r, r + 1)
    A, C = np.meshgrid(x, x, indexing="ij")
    v = np.exp(2j * np.pi * w * (A * A + A * C + (d + 1) // 4 * C * C).astype(float)).ravel()
    lab = ((A % 8) * 8 + C % 8).ravel()
    return np.bincount(lab, v.real, 64) + 1j * np.bincount(lab, v.imag, 64)


def job(ps):
    d = D_
    n, b = I.base(ps, d)
    us = [u for u in range(1, n) if math.gcd(u, n) == 1]
    lines, lone = {}, ([], [])
    for u in us:
        m, n1, x, z = I.line(ps, n, b, u, d)
        lines[u] = [eis((2 * m, 0), (n1 * x, n1), d, D) for D, _ in TWISTS]
        if max(ps) < LONE_TOP:
            lone[0].append([v * math.sqrt(d) * m / (2 * math.pi) for v in lines[u]])
            lone[1].append(np.concatenate([coset_thetas(z / d / 2.0 ** j, d).conjugate() for j in JS]))
    pairs = [u for u in us if u <= n - u]
    ys = [[n * (lines[u][i] + s * lines[n - u][i]) for u in pairs] for i, (_, s) in enumerate(TWISTS)]
    idx = np.arange(n)
    rows = []
    for _, cmod, spec, odd in FAMILIES:
        A = atoms(n, crt([b % (n * n), cmod], [n * n, 256]), d, spec, odd)
        rows.append([(A[:, u * idx % n] @ A.conjugate().T).ravel() for u in pairs])
    return ys, rows, lone


def main():
    d = D_
    P = [p for p in range(3, 520) if isprime(p) and p != d and jacobi(-d % p, p) == 1]
    jobs = [[p] for p in P] + [[p, q] for i, p in enumerate(P) for q in P[i + 1:] if p * q < 200]
    Y = [[] for _ in TWISTS]
    R = [[] for _ in FAMILIES]
    LY, LA = [], []
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for ys, rows, lone in pool.imap_unordered(job, jobs):
            LY += lone[0]
            LA += lone[1]
            for i, y in enumerate(ys):
                Y[i] += y
            for j, r in enumerate(rows):
                R[j] += r
    print(f"d = {d}: {len(jobs)} n, {len(Y[0])} pairs of lines")
    for j, (name, *_) in enumerate(FAMILIES):
        A = np.array(R[j])
        for i, (D, s) in enumerate(TWISTS):
            y = np.array(Y[i])
            sol, *_ = np.linalg.lstsq(A, y, rcond=None)
            res = np.abs(A @ sol - y).max() / np.abs(y).max()
            na = int(round(len(sol) ** 0.5))
            sv = np.linalg.svd(sol.reshape(na, na), compute_uv=False)
            part = "+" if s > 0 else "−"
            print(f"{name} ({A.shape[1]} unknowns), {NAME[D]}, E_D(𝔟_u) {part} E_D(𝔟_(−u)): residual {res:.1e}, "
                  f"σ₂/σ₁ = {sv[1] / sv[0]:.1e}", flush=True)
    A, Y_ = np.array(LA), np.array(LY)
    print(f"cosets mod 8 at z/(2^j·d), j = {JS[0]} to {JS[-1]} ({A.shape[1]} unknowns), {len(Y_)} lines")
    for i, (D, _) in enumerate(TWISTS):
        sol, *_ = np.linalg.lstsq(A, Y_[:, i], rcond=None)
        res = np.abs(A @ sol - Y_[:, i]).max() / np.abs(Y_[:, i]).max()
        print(f"{NAME[D]}, (√d·m/2π)·E_D(𝔟): residual {res:.1e}", flush=True)


if __name__ == "__main__":
    main()
