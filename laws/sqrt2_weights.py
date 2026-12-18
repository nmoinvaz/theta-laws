"""Laws 165–167 and 170: the central values of every odd power of E's character over Q(√−2), from Maass derivatives.

Let n, b, λ = x + y√−2, τ, w, θ(τ), Θ_n(w), c = 4^k₁ 2^k₃ and σ be those of law (158), and T, T' those of (159) and
(163). Let ∂_κ^r = ∂_(κ+2r−2) ⋯ ∂_κ with ∂_κ = (1/2πi) d/dw − κ/(4π Im w), so that on e(νw) it is
P_r(ν) = Σ_i (−1)^i C(r, i) Γ(κ + r)/Γ(κ + r − i) ν^(r−i) (4π Im w)^(−i). For j ≥ 0 let r = ⌊j/2⌋ and

    j even:  ϑ^(j) = ∂_(1/2)^r θ(w/2), b odd, u = σ at n ≡ 1;    ∂_(1/2)^r Θ_n(w), b ≡ 0 mod 8, u = σ at n ≡ 3 mod 8
    j odd:   ϑ^(j) = ∂_(3/2)^r T'(w)/2, b ≡ 0 mod 8, u = σ at n ≡ 1;    ∂_(3/2)^r T(w/2), b odd, u = iχ₋₄(y) at n ≡ 3

with θ(w/2) and T(w/2) read as functions of w. Let φ_j = ψ_E^(2j+1) ⊗ (χ_((−1)^(j+1) n) ∘ N), that is
ε_E ε(β) (Nβ/n) β^(2j+1) with ε = ε₋₁ or ε₁ as j + (n − 1)/2 is even or odd, of conductor (√−2)⁵ (n).

    (165) ϑ^(j)² = u c m² θ₄(√−2)^(4j+2) λ^(2j+1) / 2^((9j − 3δ)/2) with m an integer, δ = j mod 2, and
          |L(φ_j, j + 1)| = 2^((14j − 3)/4) π^(j+1) |ϑ^(j)|² / ((1 + δ) j! n^(2j+1))
    (166) at every prime p ≡ 5, 7 mod 8, inert in Q(√−2), v_p(m) ≥ v_p(j!/(p⌊j/(p+1)⌋)!), with equality for the
          least v_p(m) over the n checked
    (167) with the sign of m fixed by ϑ^(j) = m √(u c/2^((9j − 3δ)/2)) θ₄(√−2)^(2j+1) λ^j √λ, principal roots: at
          every prime p ≡ 1, 3 mod 8, split in Q(√−2), with p ∤ n, m(j + p − 1) ≡ a_p m(j) mod p for j ≥ 1, where
          a_p is the trace of Frobenius of E, ≡ its Hasse invariant
    (170) at every inert p, with R(j) = m (p⌊j/(p+1)⌋)!/j!, p-integral by (166): R(j + p + 1) ≡ n m_1(p + 1) R(j) mod
          p for j ≥ 0, with m_1 the m of n = 1, from (168)

j = 0 is the L line of (158) with m² = Ш, j = 1 is (159) and (163), and j = 2 is (164).

Part 1 checks both lines of (165) in floating point at j ≤ 7, with L from heegner18. Part 2 recomputes m in mpmath at
j ≤ 50 and small n, where floating point cannot tell an integer, and checks (166) and (167) there.

Controls: in (165), σ = 1 and λ̄ for λ in the square line, the factor 1 + δ dropped in the L line, and the other
seven characters ε_E^(0,1) ε(β) (Nβ/n) β^(2j+1) in the L line; in (166), the same bound at the split primes 3, 11,
17, 19, 41, 43; in (167), −a_p for a_p, and j = 0; in (170), the factor n dropped.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/sqrt2_weights.py [--max 300] [--max-j 7]
       [--hp-j 50] [--jobs 4]
"""

import argparse
import math
import multiprocessing

import mpmath as mp
import numpy as np

import heegner18 as H
from common import jacobi
from sqrt2 import S2, TH4, chi4, ideal_n, lam, lift, moduli, roots

SPLIT = (3, 11, 17, 19, 41, 43)
INERT = (5, 7, 13, 23, 29, 31, 37, 47)


def shape(n, b0, j):
    """(b, den, k ↦ a(k) on k ≥ 1, κ, unit) of ϑ^(j), a sum 2 Σ_(k ≥ 1) a(k) P_r(k²/den) e(k²w/den)"""
    x, y = lam(n, b0)
    sig = (-1) ** ((n - 1) // 8)
    if j % 2 == 0 and n % 8 == 1:
        return lift(b0, n, 2, 1), 2, (lambda k: jacobi(k % n, n)), 0.5, sig
    if j % 2 == 0:
        return lift(b0, n, 8, 0), 8, (lambda k: jacobi(n, k) if k % 2 else 0), 0.5, -1j * chi4(y)
    if n % 8 == 3:
        return lift(b0, n, 2, 1), 2, (lambda k: k * jacobi(k % n, n)), 1.5, 1j * chi4(y)
    return lift(b0, n, 8, 0), 8, (lambda k: k * chi4(k) * jacobi(n, k) / 2 if k % 2 else 0), 1.5, sig


def vartheta(n, b0, j):
    """ϑ^(j) in floating point, and its unit u"""
    b, den, a, kap, unit = shape(n, b0, j)
    r = j // 2
    ks = np.arange(1, 14 * n * (1 if den == 2 else 2) + 1, dtype=np.int64)
    co = np.array([a(int(k)) for k in ks], dtype=float)
    mod = den * n * n
    ph = (ks * ks % mod) * (b % mod) % mod
    nu = ks.astype(float) ** 2 / den
    t = n * n / (4 * math.pi * S2)
    P = sum((-1) ** i * math.comb(r, i) * math.gamma(kap + r) / math.gamma(kap + r - i) * nu ** (r - i) * t ** i
            for i in range(r + 1))
    return complex(np.sum(2 * co * P * np.exp(2j * np.pi * ph / mod) * np.exp(-2 * math.pi * S2 * nu / (n * n)))), unit


def twopow(j):
    return 2 ** ((9 * j - 3 * (j % 2)) / 2)


def close(a, b, tol=1e-8):
    return abs(a - b) <= tol * max(1.0, abs(b))


def part1(task):
    """(165) at one n, every j ≤ max_j and every b"""
    n, fs, top = task
    H.init()
    c = math.prod(4 if q % 8 == 1 else 2 for q in fs)
    args = ideal_n(n, fs, roots(n)[0])
    out = []
    for j in range(top + 1):
        u = "-1" if (j + (n - 1) // 2) % 2 == 0 else "1"
        Lv, rn = H.lval(*args, *H.series(True)[u], phase=True, j=j)
        Lv = abs(Lv)
        others = [abs(H.lval(*args, *H.series(odd)[v], j=j)) for odd in (True, False) for v in H.U
                  if (odd, v) != (True, u)]
        res = dict(n=n, k=len(fs), j=j, rn=round(rn.real), rows=0, m_err=0.0, value=0, phase=0, zero=0, ctl_sig=0,
                   ctl_conj=0, ctl_delta=0, ctl_char=0, live=0)
        for b0 in roots(n):
            x, y = lam(n, b0)
            X, unit = vartheta(n, b0, j)
            m = abs(X) * math.sqrt(twopow(j) / c) / (TH4 ** (2 * j + 1) * n ** ((2 * j + 1) / 4))
            L, Lb = complex(x, y * S2), complex(x, -y * S2)
            sq = c * round(m) ** 2 * TH4 ** (4 * j + 2) / twopow(j)
            base = 2 ** ((14 * j - 3) / 4) * math.pi ** (j + 1) * abs(X) ** 2 / (math.factorial(j) * n ** (2 * j + 1))
            pred = base / (1 + j % 2)
            res["rows"] += 1
            res["m_err"] = max(res["m_err"], abs(m - round(m)))
            res["phase"] += close(X * X, unit * sq * L ** (2 * j + 1))
            if round(m) == 0:
                res["zero"] += 1
                res["value"] += Lv < 1e-8
                continue
            res["live"] += 1
            res["value"] += close(Lv, pred)
            res["ctl_sig"] += close(X * X, sq * L ** (2 * j + 1))
            res["ctl_conj"] += close(X * X, unit * sq * Lb ** (2 * j + 1))
            res["ctl_delta"] += j % 2 == 1 and close(Lv, base)
            res["ctl_char"] += sum(close(v, pred) for v in others)
        out.append(res)
    return out


def vp(m, p):
    v = 0
    while m and m % p == 0:
        m //= p
        v += 1
    return v


def mhp(n, fs, b0, j):
    """m of (165) in mpmath at the working precision"""
    b, den, a, kap, _ = shape(n, b0, j)
    r = j // 2
    w = mp.mpc(b, mp.sqrt(2)) / (n * n)
    t = 1 / (4 * mp.pi * w.imag)
    kap = mp.mpf(1) / 2 if kap == 0.5 else mp.mpf(3) / 2
    cs = [(-1) ** i * math.comb(r, i) * mp.gamma(kap + r) / mp.gamma(kap + r - i) for i in range(r + 1)]
    K = int(mp.sqrt((mp.mp.dps * 2.31 + 40 * j) * den * n * n / (2 * mp.pi * mp.sqrt(2)))) + 5
    X = mp.mpf(0)
    for k in range(1, K + 1):
        ak = a(k)
        if ak:
            nu = mp.mpf(k * k) / den
            X += 2 * mp.mpf(ak) * mp.fsum(cs[i] * nu ** (r - i) * t ** i for i in range(r + 1)) * mp.expjpi(2 * nu * w)
    c = math.prod(4 if q % 8 == 1 else 2 for q in fs)
    th4 = mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(2)))
    x, y = lam(n, b0)
    L = mp.mpc(x, y * mp.sqrt(2))
    _, _, _, _, unit = shape(n, b0, j)
    root = mp.sqrt(mp.mpc(unit) * c / mp.mpf(2) ** (mp.mpf(9 * j - 3 * (j % 2)) / 2)) * th4 ** (2 * j + 1) * L ** j \
        * mp.sqrt(L)
    return X / root


def part2(task):
    """m at one (n, b) for j ≤ top, in mpmath"""
    n, fs, b0, top = task
    mp.mp.dps = 220
    out = []
    for j in range(top + 1):
        m = mhp(n, fs, b0, j)
        mi = int(mp.nint(m.real))
        out.append((j, mi, float(abs(m - mi))))
    return n, out


def frob(p):
    """a_p of E, from its Hasse invariant mod p and the bound |a_p| < 2√p"""
    poly = [1]
    for _ in range((p - 1) // 2):
        new = [0] * (len(poly) + 3)
        for i, c in enumerate(poly):
            for d, e in ((1, 2), (2, 4), (3, 1)):
                new[i + d] = (new[i + d] + c * e) % p
        poly = new
    return poly[p - 1] % p


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300)
    ap.add_argument("--max-j", type=int, default=7)
    ap.add_argument("--hp-j", type=int, default=50)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()

    tasks = [(n, fs, args.max_j) for comp in (False, True) for n, fs in moduli(args.max, comp)][::-1]
    with multiprocessing.Pool(args.jobs) as pool:
        rows = [r for rr in pool.map(part1, tasks, chunksize=1) for r in rr]
    nn = len(tasks)
    pr = sum(t[1] == [t[0]] for t in tasks)
    print(f"(165) {nn} n below {args.max:,} ({pr} prime), every b, j ≤ {args.max_j}, floating point:")
    for j in range(args.max_j + 1):
        rr = [r for r in rows if r["j"] == j]
        g = {k: sum(r[k] for r in rr) for k in ("rows", "value", "phase", "zero", "live", "ctl_sig", "ctl_conj",
                                                 "ctl_delta", "ctl_char")}
        print(f"  j = {j}: {g['rows']} (n, b); root number +1 at {sum(r['rn'] == 1 for r in rr)} of {len(rr)} n; m "
              f"within {max(r['m_err'] for r in rr):.1e} of an integer; square line {g['phase']}; L line {g['value']}; "
              f"m = 0 = L at {g['zero']}; of the {g['live']} with m ≠ 0: σ = 1 (control) {g['ctl_sig']}, λ̄ (control) "
              f"{g['ctl_conj']}, 1 + δ dropped at odd j (control) {g['ctl_delta']}, other characters (control) "
              f"{g['ctl_char']}")

    small = [(n, fs) for comp in (False, True) for n, fs in moduli(60, comp)]
    hp = [(n, fs, b0, args.hp_j) for n, fs in small for b0 in roots(n)]
    with multiprocessing.Pool(args.jobs) as pool:
        res = pool.map(part2, hp[::-1], chunksize=1)
    err = max(e for _, out in res for _, _, e in out)
    print(f"(165) in mpmath at 220 digits, {len(hp)} (n, b) over {len(small)} n below 60, j ≤ {args.hp_j}: m within "
          f"{err:.1e} of an integer, real with the sign of (167)")
    exact = above = 0
    ctl = 0
    for j in range(args.hp_j + 1):
        ms = [out[j][1] for _, out in res]
        for p in INERT:
            want = vp(math.factorial(j), p) - vp(math.factorial(p * (j // (p + 1))), p)
            vs = [vp(m, p) for m in ms]
            exact += min(vs) == want
            above += min(vs) > want
        for p in SPLIT:
            want = vp(math.factorial(j), p) - vp(math.factorial(p * (j // (p + 1))), p)
            ctl += want > 0 and min(vp(m, p) for m, (n, _) in zip(ms, res) if n % p) >= want
    kum = dict(n=0, ok=0, neg=0, zero=0, j0=0, j0n=0)
    for p in SPLIT:
        ap = frob(p)
        for n, out in res:
            if n % p == 0:
                continue
            for j in range(args.hp_j + 2 - p):
                a, b = out[j][1], out[j + p - 1][1]
                if j == 0:
                    kum["j0n"] += 1
                    kum["j0"] += (b - ap * a) % p == 0
                    continue
                kum["n"] += 1
                kum["ok"] += (b - ap * a) % p == 0
                kum["neg"] += (b + ap * a) % p == 0
                kum["zero"] += a % p == 0
    tot = (args.hp_j + 1) * len(INERT)
    print(f"(166) p = {', '.join(map(str, INERT))}, j ≤ {args.hp_j}: least v_p(m) over the {len(hp)} (n, b) equals "
          f"v_p(j!/(p⌊j/(p+1)⌋)!) at {exact} of {tot} (j, p), exceeds it at {above}; the bound at split p "
          f"(control): holds at {ctl} of the (j, p) where it is positive")
    print(f"(167) p = {', '.join(map(str, SPLIT))}, p ∤ n, j ≥ 1, j + p − 1 ≤ {args.hp_j}: m(j + p − 1) ≡ a_p m(j) "
          f"mod p at {kum['ok']} of {kum['n']} (j, p, n, b); −a_p (control): {kum['neg']}, the "
          f"{kum['zero']} with m(j) ≡ 0; "
          f"at j = 0 (control): {kum['j0']} of {kum['j0n']}; a_p mod p = "
          f"{', '.join(f'{frob(p)} at {p}' for p in SPLIT)}")
    from inert_taylor import bound, unit
    from sqrt2_recursion import mseq
    from fractions import Fraction
    m1 = mseq(args.hp_j + 2)
    ss = dict(n=0, ok=0, ctl=0, ctl_n=0)
    for p in INERT:
        C = m1[p + 1] % p
        for n, out in res:
            R = []
            for j in range(args.hp_j + 1):
                m = out[j][1]
                if m == 0 or vp(m, p) > bound(j, p):
                    R.append(0)
                    continue
                t = j // (p + 1)
                R.append(unit(Fraction(m), p) * unit(Fraction(math.factorial(p * t)), p)
                         * pow(unit(Fraction(math.factorial(j)), p), p - 2, p) % p)
            for j in range(args.hp_j - p):
                ss["n"] += 1
                ss["ok"] += (R[j + p + 1] - n * C * R[j]) % p == 0
                if R[j] and n % p != 1:
                    ss["ctl_n"] += 1
                    ss["ctl"] += (R[j + p + 1] - C * R[j]) % p == 0
    print(f"(170) p = {', '.join(map(str, INERT))}, j + p + 1 ≤ {args.hp_j}: R(j + p + 1) ≡ n m_1(p + 1) R(j) mod p at "
          f"{ss['ok']} of {ss['n']} (j, p, n, b); the factor n dropped (control): {ss['ctl']} of {ss['ctl_n']} with "
          f"n ≢ 1 mod p")
    first = sorted({n: out for n, out in res}.items())[:4]
    for j in (5, 7, 13, 23, 25, 29):
        if j <= args.hp_j:
            print(f"      j = {j}: m at n = {', '.join(str(n) for n, _ in first)}: "
                  f"{', '.join(str(out[j][1]) for _, out in first)}")


if __name__ == "__main__":
    main()
