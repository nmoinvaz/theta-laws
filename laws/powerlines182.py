"""Law (182) at every conductor built from split primes, as a line of (180), and each step of its proof.

N is odd with every prime ≡ 1 mod 3, prime powers included, Φ is a primitive character mod N, and b, w and the
lines are those of (19) in powerlines.py: n' = gcd(u − 1, N), m = N/n', A₀ ≡ 2 mod 3 with −A₀v ≡ uw − w² mod m, and
𝔟 = mZ + (A₀ + n'ω)Z. With b₃, τ', ϑ_Φ, E⁽⁴⁾ and E⁽¹⁶⁾ as in hexcube4.py, with N for n,

    (182) L(E⁽⁴⁾ ⊗ Φ, 1) = π·|ϑ_Φ(τ')|²/(c·N),  c = √(27 + 18√3)/2 if Φ(w) = 1,  c = √(18√3 − 27)/2 if Φ(w) = ω²
          ϑ_Φ(τ') = 0 and L(E⁽⁴⁾ ⊗ Φ, 1) = 0 if Φ(w) = ω
          L(E⁽¹⁶⁾ ⊗ Φ, 1) = 0 if Φ(w) ≠ 1

The proof is that of hexcube4.py with A₀ for n'x and η = (−1)^A₀·i: at every line, with z = (A₀ + n'ω)/m,

    expand    (2√3·m/π)·E_1 = 2(b' + √3·η·β'),  (2√3·m/π)·E_2 = 2(b' − √3·η·β'),  E_0 = E¹⁶_1 = E¹⁶_2 = 0
    Poisson   (√2/3^(1/4))·(m/N)·T_u = b' − η·β'
    so        (4/√(2√3))·T_u = (N/π)·[(√3 + 1)·E_2(𝔟_u) + (√3 − 1)·E_1(𝔟_u)]
    rotation  E_c(𝔟_(uw)) = ω^(2−c)·E_c(𝔟_u) and E¹⁶_c(𝔟_(uw)) = ω^(−c)·E¹⁶_c(𝔟_u)

Checks: at every line of 5 N, the line set against the lattice and each step; at every primitive Φ of the same N,
the first line, ϑ_Φ(τ') = 0 at Φ(w) = ω, and L(E⁽¹⁶⁾ ⊗ Φ, 1) = 0 at Φ(w) ≠ 1 against PARI, with the Hecke step.

Controls, counted where they predict a different value: −η for η in the expansion and in the Poisson sum, T_(1/u)
for T_u, ϑ_Φ̄ for ϑ_Φ against PARI, and at the lines where an odd prime divides gcd(m, n'), the squarefree lattice
mZ + n'(x + ω)Z, which needs n' | A₀.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/powerlines182.py
"""

import math
import multiprocessing as mp_
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import hexcube4 as HC  # noqa: E402
import powerlines as P  # noqa: E402
import ringcomposite as R  # noqa: E402
from sqrt7conductors import characters, factor  # noqa: E402

S3 = math.sqrt(3)
OM = HC.OM
NS = ["7^2", "7^3", "13^2", "7^2 13", "19^2"]


def lines(fac):
    N, b = P.base(fac, 3, 1, 2)
    assert (b * b + 3) % (4 * N * N) == 0
    w = (b - 1) // 2 % N
    out = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, _ = P.cut(N, u)
        a0 = P.first(N, u, u * w - w * w, 2, 3)
        v1, v2 = R.reduce_pair((m, 0), (a0, n1))
        out[u % N] = (m, n1, a0, [HC.eis_basis(v1, v2, c, 1) for c in range(3)],
                      [HC.eis_basis(v1, v2, c, 2) for c in range(3)])
    return N, b, w, out


def steps(arg):
    fac = factor(arg)
    N, b, w, ln = lines(fac)
    th = HC.theta(N, HC.shift(N, b))
    idx = np.arange(N)
    c = P.new_counts(("e1", "e2", "poi", "line"))
    c.update(e0=0, f0=0, rot=0)
    for u, (m, n1, a0, E, F) in ln.items():
        bad = P.members(N, u, b, a0, False, lambda S, T: (S * (1 - u) - T * ((u * w - w * w) % N)) % N)
        P.common(c, N, u, m, n1, a0, bad)
        z = (a0 + n1 * R.W) / m
        eta = (-1) ** a0 * 1j
        X, Y = np.conjugate(HC.bser(2 * z / 3, False)), np.conjugate(HC.bser(z / 6, True))
        s = 2 * S3 * m / math.pi
        T = np.sum(th[u * idx % N] * th.conjugate())
        Ti = np.sum(th[pow(u, -1, N) * idx % N] * th.conjugate())
        lhs = math.sqrt(2) / 3 ** 0.25 * m / N * T
        rhs = N / math.pi * ((S3 + 1) * E[2] + (S3 - 1) * E[1])
        k = 4 / math.sqrt(2 * S3)
        for key, x, good, wrong in (("e1", s * E[1], 2 * (X + S3 * eta * Y), 2 * (X - S3 * eta * Y)),
                                    ("e2", s * E[2], 2 * (X - S3 * eta * Y), 2 * (X + S3 * eta * Y)),
                                    ("poi", lhs, X - eta * Y, X + eta * Y)):
            c[key] += R.close(x, good)
            P.control(c, key, x, good, wrong)
        c["line"] += R.close(k * T, rhs)
        P.control(c, "line", rhs, k * T, k * Ti)
        c["e0"] += abs(E[0]) < 1e-10
        c["f0"] += abs(F[1]) < 1e-10 and abs(F[2]) < 1e-10
        uw = u * w % N
        c["rot"] += all(R.close(ln[uw][3][cc], OM ** (2 - cc) * E[cc]) and R.close(ln[uw][4][cc], OM ** (-cc) * F[cc])
                        for cc in range(3))
    return arg, N, c, (b, w, th, ln)


def pari(arg):
    pr = P.pari_new()
    _, N, _, (b, w, th, ln) = steps(arg)
    top = int(20 * math.sqrt(108) * N)
    lat = HC.jlattice(N, w, top)
    c = dict(n=0, live=0, ok=0, zero=0, hecke=0, feq=-999, ctl=0, cplx=0, w=0, wz=0, wsum=0, s=0, sok=0, sroot=0,
             shecke=0, sfeq=-999)
    for ch in characters(factor(arg)):
        a = HC.classes(ch, w)
        c["n"] += 1
        line = sum(ch[u] * sum(v[3]) / 3 for u, v in ln.items())
        if a == 1:
            c["w"] += 1
            c["wz"] += abs(np.sum(ch * th)) < 1e-9 * N
            c["wsum"] += abs(line) < 1e-9
        else:
            lv, feq, _ = HC.lvalue(pr, ch, lat, 1, 108 * N * N, top)
            c["live"] += 1
            c["feq"] = max(c["feq"], feq)
            val = math.pi * abs(np.sum(ch * th)) ** 2 / (HC.CS[a] * N)
            c["ok"] += R.close(lv, val)
            c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
            c["hecke"] += R.close(line, lv)
            bar = math.pi * abs(np.sum(ch.conjugate() * th)) ** 2 / (HC.CS[a] * N)
            if not R.close(bar, val):
                c["cplx"] += 1
                c["ctl"] += R.close(lv, bar)
        if a != 0:
            lv, feq, root = HC.lvalue(pr, ch, lat, 2, 108 * N * N, top)
            c["s"] += 1
            c["sok"] += abs(lv) < 1e-9
            c["sroot"] += root == -1
            c["shecke"] += abs(sum(ch[u] * sum(v[4]) / 3 for u, v in ln.items())) < 1e-9
            c["sfeq"] = max(c["sfeq"], feq)
    return arg, N, c


def main():
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for arg, N, c, _ in pool.imap(steps, NS):
            print(f"N = {N} = {arg}: {c['n']} lines ({c['mixed']} mixed, {c['gcd']} with an odd prime in gcd(m, n')); "
                  f"line = lattice at {c['mem']}, the squarefree lattice (control) at {c['shape']} of {c['gcd']}; "
                  f"expansions of E_1 at {c['e1']} and E_2 at {c['e2']}, −η (control) at "
                  f"{c['e1_ctl'] + c['e2_ctl']} of {c['e1_lines'] + c['e2_lines']}; E_0 = 0 at {c['e0']}, "
                  f"E¹⁶_1 = E¹⁶_2 = 0 at {c['f0']}; Poisson sums at {c['poi']}, −η (control) at {c['poi_ctl']} of "
                  f"{c['poi_lines']}; per-line identities at {c['line']}, T_(1/u) (control) at {c['line_ctl']} of "
                  f"{c['line_lines']}; rotations at {c['rot']}", flush=True)
        for arg, N, c in pool.imap(pari, NS):
            print(f"N = {N} = {arg}: {c['n']} primitive Φ. At the {c['live']} with Φ(w) ≠ ω the first line at "
                  f"{c['ok']} ({c['zero']} with both sides 0), the Hecke step at {c['hecke']}, worst functional "
                  f"equation 2^{c['feq']:.0f}; ϑ_Φ̄ (control) at {c['ctl']} of {c['cplx']}. At the {c['w']} with "
                  f"Φ(w) = ω, ϑ_Φ(τ') = 0 at {c['wz']} and the line sum 0 at {c['wsum']}. E⁽¹⁶⁾ ⊗ Φ at the {c['s']} "
                  f"with Φ(w) ≠ 1: root number −1 at {c['sroot']}, L = 0 at {c['sok']}, the line sum 0 at "
                  f"{c['shecke']}, worst functional equation 2^{c['sfeq']:.0f}", flush=True)


if __name__ == "__main__":
    main()
