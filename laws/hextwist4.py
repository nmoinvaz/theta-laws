"""Law (181): the line of y² = x³ − 1, the twist of (19)'s curve by −4, over Q(√−3).

Let n be squarefree with every prime ≡ 1 mod 3, b odd with b² ≡ −3 mod 4n², τ = (b + √−3)/(2n²), q and w as in
(19), and φ a character of (Z/n)* nontrivial at each prime of n. E⁽⁻¹⁾: y² = x³ − 1 multiplies each term of
L(E ⊗ φ, s) for E: y² = x³ + 1 by (−4/Nβ). Then

    (181)  L(E⁽⁻¹⁾ ⊗ φ, 1) = π·|θ_φ(τ/2)|²/(48^(1/4)·n),  θ_φ(v) = Σ_k φ(k)·e(k²v)

at both classes of b mod 4n². At odd φ both sides vanish. At φ = (·/n), n ≡ 1 mod 4, it is L(1) of y² = x³ − n³.

Per line, with the lines of (19): T_u = Σ_{k ≡ ul (n)} e(k²τ/2 − l²τ̄/2) = (48^(1/4)·n/π)·E(𝔟_u), with
E(𝔟) = Σ_{β ∈ 𝔟, β ≡ 1 mod 2√−3} (−4/Nβ)/β̄. Both sides are the theta series of Z[√−3] with signs: with
S(v) = Σ_{a, c} (−1)^(a+c) e((a² + 3c²)v) = Θ(4v) − A(v) and z of the line,

    expand   (2√3·m/π)·E(𝔟_u) = conj S(z/3)
    Poisson  √(2√3)·T_u = √2·(n/m)·conj S(z/3)

T_(−u) = T_u as θ_(−r) = θ_r, so E(𝔟_(−u)) = E(𝔟_u), and L = 0 at odd φ.

Checks: the line against PARI at every φ of 12 n, at both classes of b; φ = (·/n) against L(1) of PARI's
y² = x³ − n³ and y² = x³ + n³ at every squarefree n < 1500 with every prime ≡ 1 mod 3; the expansion, the Poisson
sum, the per-line identity and E(𝔟_(−u)) = E(𝔟_u) at every line of 12 n.

Controls, counted where they predict a different value: θ_φ(τ), the point of (19), for θ_φ(τ/2) and θ_φ̄ for θ_φ
against PARI; Θ(4v) + A(v) for S(v) in the expansion and the Poisson sum; T_(1/u) for T_u in the per-line
identity.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/hextwist4.py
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
from ringclass import odd_k, theta_k  # noqa: E402

C = 48 ** 0.25
PARI_PS = ([7], [13], [19], [31], [37], [43], [61], [67], [73], [79], [7, 13], [7, 19])


def eis(m, n1, x):
    """Σ_{β ∈ 𝔟, β ≡ 1 mod 2√−3} (−4/Nβ)/β̄, Hecke-regularized, in a reduced basis of 𝔟"""
    v1, v2 = R.reduced(m, n1, x)
    c = np.zeros((24, 24))
    for j in range(24):
        for k in range(24):
            re, im = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            if re % 2 and im % 2 == 0 and (re + im) % 3 == 1:
                c[j, k] = 1 if R.nrm((re, im)) % 4 == 1 else -1
    return R.hecke(c, 24, R.cx(v2) / R.cx(v1)).conjugate() / R.cx(v1).conjugate()


def lvalue(pari, ch, lat, top):
    """L(E⁽⁻¹⁾ ⊗ φ, 1) by PARI at conductor 144n², with the root number that passes the functional equation"""
    N, beta, u = lat
    a = np.zeros(top + 1)
    np.add.at(a, N, (beta * ch[u]).real * np.where(N % 4 == 1, 1, -1))
    vec = pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]")
    n = len(ch)
    best = None
    for root in (1, -1):
        ld = pari.lfuncreate([vec, 0, [0, 1], 2, 144 * n * n, root])
        feq = float(pari.lfuncheckfeq(ld))
        if best is None or feq < best[0]:
            best = (feq, ld)
    return float(pari.real(pari.lfun(best[1], 1))), best[0]


def theta(n, b, half=True):
    """θ_r(v) = Σ_{k ≡ r mod n} e(k²v) over r mod n, at v = τ/2 or τ"""
    md = (4 if half else 2) * n * n
    top = int(n * math.sqrt(md / (n * n) * 45 / (2 * math.pi * math.sqrt(3)))) + 6
    k = np.arange(-top, top + 1)
    ph = (k * k % md) * (b % md) % md
    t = np.exp(2j * np.pi * ph / md - 2 * np.pi * math.sqrt(3) * k.astype(float) ** 2 / md)
    out = np.zeros(n, complex)
    np.add.at(out, k % n, t)
    return out


def against_pari(ps):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(40)
    n, b, w = R.base(ps)
    top = int(20 * math.sqrt(144) * n)
    lat = R.lattice(n, w, top)
    ths = [theta(n, b), theta(n, b + 2 * n * n)]
    plain = theta(n, b, False)
    c = dict(n=0, odd=0, ok=0, ok2=0, zero=0, feq=-999, ctl=0, cplx=0, pctl=0, plines=0)
    for ch in R.characters(ps):
        lv, feq = lvalue(pari, ch, lat, top)
        c["n"] += 1
        c["odd"] += ch[-1].real < 0
        c["feq"] = max(c["feq"], feq)
        vals = [math.pi * abs(np.sum(ch * th)) ** 2 / (C * n) for th in ths]
        c["ok"] += R.close(lv, vals[0])
        c["ok2"] += R.close(lv, vals[1])
        c["zero"] += abs(lv) < 1e-9 and abs(vals[0]) < 1e-9
        bar = math.pi * abs(np.sum(ch.conjugate() * ths[0])) ** 2 / (C * n)
        if not R.close(bar, vals[0]):
            c["cplx"] += 1
            c["ctl"] += R.close(lv, bar)
        alt = math.pi * abs(np.sum(ch * plain)) ** 2 / (C * n)
        if not R.close(alt, vals[0]):
            c["plines"] += 1
            c["pctl"] += R.close(lv, alt)
    return n, c


def per_line(ps):
    n, b, w = R.base(ps)
    t = theta(n, b)
    idx = np.arange(n)
    E = {u: eis(*R.line(ps, n, w, u)[:3]) for u in range(1, n) if math.gcd(u, n) == 1}
    c = dict(n=0, mixed=0, exp=0, poi=0, sc=0, exp_ctl=0, poi_ctl=0, line=0, sym=0, ctl=0, lines=0)
    k = C * n / math.pi
    for u, e in E.items():
        m, _, _, z, _ = R.line(ps, n, w, u)
        T = np.sum(t[u * idx % n] * t.conjugate())
        good = (theta_k(4 * z / 3) - odd_k(z / 3)).conjugate()
        bad = (theta_k(4 * z / 3) + odd_k(z / 3)).conjugate()
        lhs, rhs = 2 * math.sqrt(3) * m / math.pi * e, math.sqrt(2 * math.sqrt(3)) * m / (math.sqrt(2) * n) * T
        c["exp"] += R.close(lhs, good)
        c["poi"] += R.close(rhs, good)
        if not R.close(good, bad):
            c["sc"] += 1
            c["exp_ctl"] += R.close(lhs, bad)
            c["poi_ctl"] += R.close(rhs, bad)
        c["n"] += 1
        c["mixed"] += 1 < m < n
        c["line"] += R.close(T, k * e)
        c["sym"] += R.close(E[n - u], e)
        Ti = np.sum(t[pow(u, -1, n) * idx % n] * t.conjugate())
        if not R.close(Ti, T):
            c["lines"] += 1
            c["ctl"] += R.close(Ti, k * e)
    return n, c


def twists(top):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    out = dict(n1=0, ok1=0, z1=0, n3=0, ok3=0)
    for n in range(7, top, 2):
        fa = pari.factor(n)
        ps = [int(p) for p in fa[0]]
        if any(int(x) > 1 for x in fa[1]) or any(p % 3 != 1 for p in ps) or not all(isprime(p) for p in ps):
            continue
        _, b, _ = R.base(ps)
        phi = np.array([int(pari.kronecker(r, n)) for r in range(n)])
        val = math.pi * abs(np.sum(phi * theta(n, b))) ** 2 / (C * n)
        if n % 4 == 1:
            lv = float(pari.ellL1(pari.ellinit([0, 0, 0, 0, -n ** 3])))
            out["n1"] += 1
            out["ok1"] += R.close(lv, val)
            out["z1"] += abs(lv) < 1e-9
        else:
            lv = float(pari.ellL1(pari.ellinit([0, 0, 0, 0, n ** 3])))
            out["n3"] += 1
            out["ok3"] += abs(lv) < 1e-9 and abs(val) < 1e-9
    return out


def main():
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, c in pool.imap(against_pari, PARI_PS):
            print(f"n = {n}: {c['n']} characters nontrivial at each prime ({c['odd']} odd); the line at {c['ok']} at "
                  f"b and {c['ok2']} at b + 2n² ({c['zero']} with both sides 0); worst functional equation "
                  f"2^{c['feq']:.0f}; θ_φ̄ (control) at {c['ctl']} of {c['cplx']}, θ_φ(τ) (control) at {c['pctl']} "
                  f"of {c['plines']}", flush=True)
        for n, c in pool.imap(per_line, R.STEPS):
            print(f"n = {n}: {c['n']} lines ({c['mixed']} mixed); expansions at {c['exp']} and Poisson sums at "
                  f"{c['poi']}, with Θ(4v) + A(v) (control) at {c['exp_ctl']} and {c['poi_ctl']} of {c['sc']}; "
                  f"per-line identity at {c['line']}, with T_(1/u) "
                  f"(control) at {c['ctl']} of {c['lines']}; E(𝔟_(−u)) = E(𝔟_u) at {c['sym']}", flush=True)
    t = twists(1500)
    print(f"φ = (·/n) at squarefree n < 1500 with every prime ≡ 1 mod 3: L(y² = x³ − n³, 1) at {t['ok1']} of the "
          f"{t['n1']} n ≡ 1 mod 4 ({t['z1']} with L = 0); L(y² = x³ + n³, 1) = θ = 0 at {t['ok3']} of the {t['n3']} "
          f"n ≡ 3 mod 4", flush=True)


if __name__ == "__main__":
    main()
