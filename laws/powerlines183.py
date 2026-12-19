"""Law (183) at every conductor built from split primes, as a line of (180), and each step of its proof.

N is odd with every prime ≡ 1 mod 3, prime powers included, and φ is a primitive character mod N. Let b′ be odd with
3 | b′ and b′² ≡ −3 mod 4N², w₁ = (b′ − 1)/2 mod N, π₁ the ideal of norm N with ω ≡ w₁ mod π₁, and τ_R, θ_r, ϑ_r,
θ_φ, ϑ_φ and F as in (20) with N for p. Then (183) holds as at squarefree n:

    (183) L(F ⊗ φ, 1) = 2π·|θ_φ|²/(9·3^(1/4)·N)          if φ(w₁) = 1
          L(F ⊗ φ, 1) = π·|ϑ_φ|²/(c·N), φ odd,  c = 2·3^(3/4) if φ(w₁) = 1,  c = 3^(3/4) if φ(w₁) = ω
          ϑ_φ = 0 and L(F ⊗ φ, 1) = 0 if φ(w₁) = ω²;  L(F ⊗ φ, 1) = 0 if φ(w₁) = ω and φ is even

The lines are those of (19) in powerlines.py with w = w₁²: n′ = gcd(u − 1, N), m = N/n′, v = (u − 1)/n′,
A₀ ≡ 2 mod 3 with −A₀v ≡ uw − w² mod m, and 𝔟_u = mZ + (A₀ + n′ω)Z. The proof is that of fermatcomposite.py with
A₀ for n′x, z = (A₀ + n′ω)/m and z₉ = (A₉ + n′ω)/m, A₉ ≡ A₀ mod m, A₉ ≡ 5n′ mod 9. At every line,

    Poisson  X_u = 3^(−1/4)(N/m) Σ (−1)^d e^(−πit/3) e^(πi·htd/m) e^(−π|dτ_R − Nt|²/(√3m²))
             Y_u = 3^(−3/4)(N/m) Σ (−1)^(d+t) e^(πi·htd/m) e^(−π|3dτ_R − Nt|²/(3√3m²))
    closed   X_u = 3^(−1/4)(N/m)·conj B(z/3),  Y_u = 3^(−3/4)(N/m)·conj Θ₃(z₉/9)
    Hecke    m·G_5(𝔟_u) = 4π/(3√3)·conj B(z/3),  m·[H(𝔟_u) − H(𝔟_−u)] = 4π/√3·conj Θ₃(z₉/9),  H = G_3 + 2G_5

with h = 2w′ + n′, w′v ≡ 1 mod m, the (u + 1)/(u − 1) of the squarefree proof times n′. The relation
ϑ_r + ω²ϑ_(w₁r) + ωϑ_(w₁²r) = 0 follows by Möbius over the levels N/g, as ϑ_(gr) at level N is ϑ_r at level N/g.

Checks: at every line of 5 N, the line set against the lattice and each step, the relation at every unit r, and
the levels; at every primitive φ of the same N against PARI, the three lines with the Hecke step and the root number,
the curves y² = x³ + 16, x³ + 1, x³ + 4 against F ⊗ φ at φ(w₁) = 1, ω, ω², and (19) at φ(w) = ω² by Hecke's step.
There is no primitive cubic φ at a prime power.

Controls, counted where they predict a different value: −u for u in the per-line identities, −h in the Poisson sums,
z + 1 and A₉ ≡ 2n′ mod 9 in the closed forms, ω and ω² swapped in the relation, θ_φ̄ and ϑ_φ̄ for θ_φ and ϑ_φ, the
opposite root number, the other two curves, and at the lines where an odd prime divides gcd(m, n′), the squarefree
lattice mZ + n′(x + ω)Z, which needs n′ | A₀.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/powerlines183.py
"""

import math
import multiprocessing as mp_
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import fermat as FM  # noqa: E402
import fermatcomposite as FC  # noqa: E402
import powerlines as P  # noqa: E402
import ringcomposite as R  # noqa: E402
from ringclass import hecke  # noqa: E402
from sqrt7conductors import characters, factor  # noqa: E402

S3 = math.sqrt(3)
OM = FC.OM
NS = ["7^2", "7^3", "13^2", "7^2 13", "19^2"]


def g_a(v1, v2, a):
    """G_a(𝔟) = Σ ζ_β^a/β̄ over β ∈ 𝔟 = v1·Z + v2·Z prime to 3, by Hecke's expansion"""
    t = np.zeros((3, 3), complex)
    for j in range(3):
        for k in range(3):
            re, im = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            if (re % 3, im % 3) in FM.ZETA:
                t[j, k] = FM.ZETA[re % 3, im % 3] ** a
    return hecke(t.conjugate(), 3, R.cx(v2) / R.cx(v1)).conjugate() / R.cx(v1).conjugate()


def lines(fac):
    N, b = P.base(fac, 3, 3, 6)
    assert (b * b + 3) % (4 * N * N) == 0 and b % 6 == 3
    w1 = (b - 1) // 2 % N
    w = w1 * w1 % N                                          # w ≡ ω mod q = π̄₁
    out = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, v = P.cut(N, u)
        a0 = P.first(N, u, u * w - w * w, 2, 3)
        v1, v2 = R.reduce_pair((m, 0), (a0, n1))
        h = 2 * pow(v, -1, m) + n1 if m > 1 else 1
        out[u % N] = (m, n1, a0, h, {a: g_a(v1, v2, a) for a in (1, 3, 5)})
    return N, b, w1, w, out


def poisson(N, b, m, h, odd):
    """the Poisson sums of X_u or Y_u, times m/N"""
    tau = complex(-b / 2, S3 / 2)
    s = 3 if odd else 1
    D, T = np.meshgrid(np.arange(-6 * m - 8, 6 * m + 9), np.arange(-6 * m // N - 8, 6 * m // N + 9))
    T = T + np.rint(-s * D * b / (2 * N)).astype(np.int64)
    g = np.abs(s * D * tau - N * T) ** 2 / (s * S3 * m * m)
    ok = g < 60
    D, T, g = D[ok], T[ok], g[ok]
    ph = np.exp(1j * np.pi * (h * T * D % (2 * m)) / m)
    if odd:
        return 3 ** -0.75 * np.sum(ph * (-1.0) ** (D + T) * np.exp(-np.pi * g))
    return 3 ** -0.25 * np.sum(ph * np.exp(-1j * np.pi * T / 3) * (-1.0) ** D * np.exp(-np.pi * g))


def z9(m, n1, a0, shift):
    a9 = next(y for y in range(a0 % m, a0 % m + 9 * m, m) if (y - shift * n1) % 9 == 0) if m > 1 else shift
    return complex(a9 - n1 / 2, n1 * S3 / 2) / m


def steps(arg):
    fac = factor(arg)
    N, b, w1, w, ln = lines(fac)
    th, va = FC.thetas(N, b)
    idx = np.arange(N)
    c = P.new_counts(("x", "y", "bx", "bg", "ty", "th", "px", "py", "rel"))
    c.update(g1=0, lev=0, lev_n=0)
    for u, (m, n1, a0, h, g) in ln.items():
        bad = P.members(N, u, b, a0, False, lambda S, T: (S * (1 - u) - T * ((u * w - w * w) % N)) % N)
        P.common(c, N, u, m, n1, a0, bad)
        X = np.sum(th[u * idx % N] * th.conjugate())
        Xm = np.sum(th[(N - u) * idx % N] * th.conjugate())
        Y = np.sum(va[u * idx % N] * va.conjugate())
        Ym = np.sum(va[(N - u) * idx % N] * va.conjugate())
        gm = ln[(N - u) % N][4]
        H = g[3] + 2 * g[5] - gm[3] - 2 * gm[5]
        z = (a0 + n1 * R.W) / m
        bz, bc = np.conjugate(FM.borwein(z)), np.conjugate(FM.borwein(z + 1))
        t9, tc = np.conjugate(FC.theta3(z9(m, n1, a0, 5))), np.conjugate(FC.theta3(z9(m, n1, a0, 2)))
        for key, lhs, good, wrong in (("x", X, 3 ** 1.25 * N / (4 * math.pi) * g[5], Xm),
                                      ("y", Y, N / (4 * math.pi * 3 ** 0.25) * H, Ym),
                                      ("bx", m / N * X, 3 ** -0.25 * bz, 3 ** -0.25 * bc),
                                      ("bg", m * g[5], 4 * math.pi / (3 * S3) * bz, 4 * math.pi / (3 * S3) * bc),
                                      ("ty", m / N * Y, 3 ** -0.75 * t9, 3 ** -0.75 * tc),
                                      ("th", m * H, 4 * math.pi / S3 * t9, 4 * math.pi / S3 * tc),
                                      ("px", m / N * X, poisson(N, b, m, h, False), poisson(N, b, m, -h, False)),
                                      ("py", m / N * Y, poisson(N, b, m, h, True), poisson(N, b, m, -h, True))):
            c[key] += R.close(lhs, good)
            P.control(c, key, lhs, good, wrong)
        c["g1"] += abs(g[1]) < 1e-9
        rel = va[u] + OM ** 2 * va[w1 * u % N] + OM * va[w1 * w1 * u % N]
        swap = va[u] + OM * va[w1 * u % N] + OM ** 2 * va[w1 * w1 * u % N]
        c["rel"] += abs(rel) < 1e-9
        P.control(c, "rel", rel, 0, swap)
    for p in fac:
        _, vb = FC.thetas(N // p, b)
        k = np.arange(N // p)
        c["lev_n"] += 1
        c["lev"] += np.abs(va[p * k % N] - vb).max() < 1e-9
    return arg, N, c


def pari(arg):
    pr = P.pari_new()
    fac = factor(arg)
    N, b, w1, w, ln = lines(fac)
    th, va = FC.thetas(N, b)
    top9, top27, topE = int(60 * N), int(20 * math.sqrt(27) * N), int(120 * N)
    lats = {9: FC.lattice(N, w1, top9, "F"), 27: FC.lattice(N, w1, top27, "F")}
    latE = FC.lattice(N, w1, topE, "E")
    odd6 = np.array([math.gcd(k, 6 * N) == 1 for k in range(top27 + 1)])
    E19 = {u: P.eis19(m, n1, a0, 1) for u, (m, n1, a0, _, _) in ln.items()}
    c = dict(n=0, kinds=[0, 0, 0], feq=-99, root=0, other=0, hecke=0, ok=0, k0=0, ctl=0, cplx=0, odd=[0, 0],
             odd_ok=[0, 0], odd_ctl=[0, 0], odd_cn=[0, 0], vz=0, vz_n=0, zero=0, zero_n=0, fam=0, fam_ctl=0,
             e19=0, e19_n=0, e19z=0, e19z_n=0)
    for ch in characters(fac):
        kd, par = FC.kind(ch[w1]), 1 if ch[N - 1].real > 0 else -1
        want = 1 if kd == 0 else -1 if kd == 2 else -par
        lev, top = (9, top9) if kd == 1 else (27, top27)
        a = FC.coeffs(lats[lev], ch, 0, top)
        lv, feq, root, other = FC.lval(pr, a, lev * N * N)
        c["n"] += 1
        c["kinds"][kd] += 1
        c["feq"] = max(c["feq"], feq)
        c["root"] += root == want
        c["other"] += other < -10
        c["hecke"] += R.close(sum(ch[u] * sum(g.values()) / 6 for u, (_, _, _, _, g) in ln.items()), lv)
        if kd == 0:
            c["k0"] += 1
            val = FC.CR * abs(np.sum(ch * th)) ** 2 / N
            bar = FC.CR * abs(np.sum(ch.conjugate() * th)) ** 2 / N
            c["ok"] += R.close(lv, val)
            if not R.close(bar, val):
                c["cplx"] += 1
                c["ctl"] += R.close(lv, bar)
        if par < 0 and kd < 2:
            val = FC.CO[kd] * abs(np.sum(ch * va)) ** 2 / N
            bar = FC.CO[kd] * abs(np.sum(ch.conjugate() * va)) ** 2 / N
            c["odd"][kd] += 1
            c["odd_ok"][kd] += R.close(lv, val)
            if not R.close(bar, val):
                c["odd_cn"][kd] += 1
                c["odd_ctl"][kd] += R.close(lv, bar)
        if kd == 2:
            c["vz_n"] += 1
            c["vz"] += abs(np.sum(ch * va)) < 1e-9 * np.abs(va).max()
        if kd == 2 or (kd == 1 and par > 0):
            c["zero_n"] += 1
            c["zero"] += abs(lv) < 1e-10
        t = min(top, topE)
        for e in range(3):                                    # E⁽ᵉ⁾: y² = x³ + 4^e, weighted by ω^(e·j(β))
            hit = np.abs((FC.coeffs(latE, ch, e, t) - a[:t + 1])[odd6[:t + 1]]).max() < 1e-9
            c["fam" if e == (2 + kd) % 3 else "fam_ctl"] += hit
        if kd == 1:
            le = sum(ch[u] * v for u, v in E19.items()).real
            if par < 0:
                c["e19_n"] += 1
                c["e19"] += R.close(le, 3 ** 0.25 * math.pi * abs(np.sum(ch * va)) ** 2 / (2 * N))
            else:
                c["e19z_n"] += 1
                c["e19z"] += abs(le) < 1e-9
    return arg, N, c


def report_steps(arg, N, c):
    def f(k):
        return f"{c[k]}" + (f", control at {c[k + '_ctl']} of {c[k + '_lines']}" if c[k + "_lines"] else "")
    print(f"N = {N} = {arg}: {c['n']} lines ({c['mixed']} mixed, {c['gcd']} with an odd prime in gcd(m, n′)); "
          f"line = lattice at {c['mem']}, the squarefree lattice (control) at {c['shape']} of {c['gcd']}; Poisson "
          f"sums X_u at {f('px')} (−h), Y_u at {f('py')} (−h)")
    print(f"N = {N} = {arg}: X_u = 3^(5/4)N/(4π)·G_5 at {f('x')} (−u); Y_u = N/(4π·3^(1/4))·[H(𝔟_u) − H(𝔟_−u)] at "
          f"{f('y')} (−u); G_1 = 0 at {c['g1']}; X_u = 3^(−1/4)(N/m)·conj B(z/3) at {f('bx')} (z + 1); m·G_5 = "
          f"4π/(3√3)·conj B(z/3) at {f('bg')} (z + 1)")
    print(f"N = {N} = {arg}: Y_u = 3^(−3/4)(N/m)·conj Θ₃(z₉/9) at {f('ty')} (A₉ ≡ 2n′ mod 9); m·[H(𝔟_u) − "
          f"H(𝔟_−u)] = 4π/√3·conj Θ₃(z₉/9) at {f('th')} (A₉ ≡ 2n′); the relation at the units r at {f('rel')} "
          f"(ω, ω² swapped); ϑ_(pr) at level N = ϑ_r at level N/p at {c['lev']} of {c['lev_n']} primes p",
          flush=True)


def report_pari(arg, N, c):
    print(f"N = {N} = {arg}: {c['n']} primitive φ, φ(w₁) = 1, ω, ω² at {c['kinds'][0]}, {c['kinds'][1]}, "
          f"{c['kinds'][2]}; worst functional equation 2^{c['feq']:.0f}; root number as at primes at {c['root']}, "
          f"the other passing (control) at {c['other']}; Hecke step at {c['hecke']}")
    print(f"N = {N} = {arg}: first line at {c['ok']} of {c['k0']}, θ_φ̄ (control) at {c['ctl']} of {c['cplx']}; "
          f"second line at φ(w₁) = 1 at {c['odd_ok'][0]} of {c['odd'][0]} and at ω at {c['odd_ok'][1]} of "
          f"{c['odd'][1]}, ϑ_φ̄ (control) at {c['odd_ctl'][0]} of {c['odd_cn'][0]} and {c['odd_ctl'][1]} of "
          f"{c['odd_cn'][1]}; ϑ_φ = 0 at {c['vz']} of the {c['vz_n']} with φ(w₁) = ω²; L = 0 at {c['zero']} of "
          f"{c['zero_n']}")
    print(f"N = {N} = {arg}: the a_k prime to 6N of F ⊗ φ equal those of y² = x³ + 16, 1, 4 at φ(w₁) = 1, ω, ω² at "
          f"{c['fam']} of {c['n']}, the other two curves (control) at {c['fam_ctl']}; at φ(w) = ω², L(E ⊗ φ, 1) of "
          f"y² = x³ + 1 by Hecke's step is 3^(1/4)π|ϑ_φ|²/(2N) at {c['e19']} of the {c['e19_n']} odd φ and 0 at "
          f"{c['e19z']} of the {c['e19z_n']} even φ", flush=True)


def main():
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        jobs = [(report_steps, pool.apply_async(steps, (a,))) for a in NS]
        jobs += [(report_pari, pool.apply_async(pari, (a,))) for a in NS]
        for rep, job in jobs:
            rep(*job.get())


if __name__ == "__main__":
    main()
