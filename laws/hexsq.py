"""Law 42: the central values X_χ(k) of (39) at every k, exactly, from Taylor coefficients at √−3 and z₃.

ψ, Ω, s_χ and X_χ(k) = (k − 1)! (π/√3)^(k−1) s_χ^(2k−1) L(ψ^(2k−1) ⊗ χ, k) / Ω^(2k−1) are as in (39), now at every
k ≥ 1. With T_f(z₀) at index m as in taylor.py, z₃ = (1 + √−3)/2, and

    s(m) = (32√3)^m T_θ₃(√−3),  u(m) = (32√3)^m T_η³(√−3),  v(m) = (8√−3)^m T_θ₃(z₃),
    e(m) = (16√3)^m T_θ₂(√−3),  f(m) = (16√3)^m T_θ₄(√−3) = ē(m),

    (42) X_1(2m + 1)   = ε_m e(m) f(m) / (6 · 36^m),   ε_m = 1 at m ≡ 0, −1 at m ≡ 1 mod 3; e(m) = 0 at m ≡ 2 mod 3
         X_−4(2m + 1)  = v(m)² / (2 · 4^m)
         X_−8(2m + 1)  = s(m)² / 4^m
         X_8(2m + 2)   = u(m)² / (6 · 36^m)

s, u, v are integers. e(m) is an integer at m ≡ 0 and an integer times 1 + √3 at m ≡ 1 mod 3. The other
parities have root number −1, so L = 0 there.

The script computes the Taylor sides exactly and X_χ(k) from PARI's lfun, as hexwt.py does, at every k ≤ --kmax with
root number +1, and checks each line exactly against the fraction PARI's value rounds to.

Controls: in each line, the Taylor side of another line at the same k; θ₃ at √−3 for θ₃ at z₃ in the second line;
θ₃ at z₃ for θ₃ at √−3 in the third; ε_m = 1 throughout in the first.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/hexsq.py [--kmax 161] [--jobs 4]
"""

import argparse
import multiprocessing
from collections import Counter
from fractions import Fraction

from rvz7d import Quad
from taylor import exact

S2 = {"1": 1, "-4": 3, "8": 2, "-8": 6}                                 # s_χ²
COND = {"1": 36, "-4": 144, "8": 576, "-8": 576}
H = Fraction(1, 2)
R3 = (Quad(3, H, Fraction(-1, 4)), Quad(3, H, Fraction(1, 4)), Quad(3, 0, Fraction(1, 4)))   # at √−3
Z3 = (Quad(-3, H, H), Quad(-3, H, -H), Quad(-3, 0))                      # at z₃, in Q(√−3)


def scaled(top, pt, lin, c, k=H):
    """c^m T_m for m ≤ top"""
    out = []
    for m, t in enumerate(exact(top, *pt, lin, k)):
        for _ in range(m):
            t = t * c
        out.append(t)
    return out


def rational(t):
    assert t.b == 0
    return t.a


def X(job):
    """X_χ(k) as the fraction PARI's value rounds to, whether it is that close, and the functional equation check"""
    k, chi = job
    try:
        from hecke import central, pari
        digits = 100 + 5 * k
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        L, feq = central(3, k, chi, COND[chi], bits)
        base = pari(f"my(om = real(ellinit([0,0,0,0,1]).omega[1]));"
                    f"({k}-1)!*(Pi/sqrt(3))^{k - 1}*sqrt({S2[chi]})^{2 * k - 1}/om^{2 * k - 1}")
        x = L * base
        q = pari.bestappr(x, pari(10) ** (2 * digits // 5))
        ok = bool(pari.abs(x - q) < pari(10) ** (-digits // 5))
        return k, chi, str(q), ok, int(feq)
    except Exception as e:                                              # PARI errors do not unpickle in the pool
        return k, chi, str(e), False, 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=161)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = args.kmax // 2
    c32, c16, c8 = Quad(3, 0, 32), Quad(3, 0, 16), Quad(-3, 0, 8)
    s = [rational(t) for t in scaled(top, R3, (1, -1), c32)]
    u = [rational(t) for t in scaled(top, R3, (0, 0), c32, Fraction(3, 2))]
    v = [rational(t) for t in scaled(top, Z3, (1, -1), c8)]
    vc = [rational(t) for t in scaled(top, R3, (1, -1), Quad(3, 0, 8))]  # control: θ₃ at √−3, scaled as v
    sc = [rational(t) for t in scaled(top, Z3, (1, -1), Quad(-3, 0, 32))]
    e = scaled(top, R3, (1, 2), c16)
    f = scaled(top, R3, (-2, -1), c16)
    ef = [rational(a * b) for a, b in zip(e, f)]
    assert all(x.denominator == 1 for x in s + u + v + [t.a for t in e] + [t.b for t in e])
    assert all(a.a == b.a and a.b == -b.b for a, b in zip(e, f))
    assert all(e[m].b == 0 if m % 3 == 0 else e[m].a == e[m].b if m % 3 == 1 else e[m].a == e[m].b == 0
               for m in range(top + 1))                           # e(m) in Q, Q·(1 + √3), 0 by m mod 3

    def eps(m):
        return 1 if m % 3 == 0 else -1

    side = {"1": lambda m: eps(m) * ef[m] / (6 * 36 ** m), "-4": lambda m: v[m] ** 2 / (2 * 4 ** m),
            "-8": lambda m: s[m] ** 2 / 4 ** m, "8": lambda m: u[m] ** 2 / (6 * 36 ** m)}
    ctl = {"1": [("ε = 1", lambda m: ef[m] / (6 * 36 ** m))],
           "-4": [("θ₃ at √−3", lambda m: vc[m] ** 2 / (2 * 4 ** m))],
           "-8": [("θ₃ at z₃", lambda m: sc[m] ** 2 / 4 ** m)], "8": []}
    jobs = [(k, chi) for k in range(1, args.kmax + 1, 2) for chi in ("1", "-4", "-8")
            if not (chi == "1" and k % 6 == 5)] + [(k, "8") for k in range(2, args.kmax + 1, 2)]
    jobs.sort(key=lambda j: -j[0])
    with multiprocessing.Pool(args.jobs) as pool:
        res = list(pool.imap_unordered(X, jobs))
    bad = [r for r in res if not r[3]]
    assert not bad, bad[:3]
    c = Counter()
    feq = max(r[4] for r in res)
    for k, chi, x, _, _ in res:
        x = Fraction(x)
        m = (k - 1) // 2 if k % 2 else (k - 2) // 2
        c[chi] += 1
        c[chi, "ok"] += x == side[chi](m)
        for other, fn in side.items():
            c[chi, "other"] += other != chi and x == fn(m)
        for name, fn in ctl[chi]:
            c[chi, name] += x == fn(m)
    print(f"(42) at k ≤ {args.kmax} with root number +1; functional equations to 2^{feq}")
    print(f"  s(m) = {', '.join(str(x) for x in s[:7])}, …")
    print(f"  u(m) = {', '.join(str(x) for x in u[:7])}, …")
    print(f"  v(m) = {', '.join(str(x) for x in v[:7])}, …")
    print(f"  e(m) = {', '.join(f'{t.a} + {t.b}√3' if t.b else str(t.a) for t in e[:8])}, …")
    print("  line             k       matches  controls: another line  other")
    for chi, label, par in (("1", "X_1(2m + 1)", "odd, ≢ 5 mod 6"), ("-4", "X_−4(2m + 1)", "odd"),
                            ("-8", "X_−8(2m + 1)", "odd"), ("8", "X_8(2m + 2)", "even")):
        n = c[chi]
        others = ", ".join(f"{name} {c[chi, name]}" for name, _ in ctl[chi]) or "–"
        print(f"  {label:14s}  {par:15s}  {c[chi, 'ok']:3d}/{n:<3d}  {c[chi, 'other']:3d}  {others}")


if __name__ == "__main__":
    main()
