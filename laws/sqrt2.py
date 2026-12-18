"""Laws 157–159: theta values at the CM points of Q(√−2) as square roots of central values, with their phases.

Let n be odd and squarefree with every prime p | n split in K = Q(√−2), so p ≡ 1 or 3 mod 8, k₁ and k₃ of each. Let
b² ≡ −2 mod n², λ = x + y√−2 the divisor of b − √−2 of norm n with x ≡ 1 or 3 mod 8, τ = (b + √−2)/(2n²) and
w = (b + √−2)/n². With sums over k ∈ Z, θ₀(τ) = Σ e^(2πik²τ), θ(τ) = Σ (k/n) e^(2πik²τ), θ₂(w) = Σ_(k odd) e^(πik²w/4)
and Θ_n(w) = Σ_(k odd) (n/|k|) e^(πik²w/4). E is y² = x³ + 4x² + 2x, of conductor 256 with CM by Z[√−2], and E^(d) is
y² = x³ + 4dx² + 2d²x.

    (157) θ₀(τ) = λ θ₃(√−2)                b even, n ≡ 1 mod 8
          θ₀(τ) = −iχ₋₄(xy) λ θ₃(√−2)      b even, n ≡ 3 mod 8
          θ₀(τ) = (−1)^(y/2) λ θ₄(√−2)     b odd,  n ≡ 1 mod 8
          θ₀(τ) = λ θ₄(√−2)                b odd,  n ≡ 3 mod 8
          θ₂(w) = λ θ₂(√−2) at n ≡ 1 and iχ₋₄(xy) λ θ₂(√−2) at n ≡ 3 mod 8, b ≡ 0 mod 8
    (158) L(E^(−n), 1) = π |ϑ|²/(2^(3/4) n),   ϑ² = σ c Ш θ₄(√−2)² λ,   c = 4^k₁ 2^k₃
          ϑ = θ(τ), b odd, σ = (−1)^((n−1)/8) at n ≡ 1 mod 8;  ϑ = Θ_n(w), b ≡ 0 mod 8, σ = −iχ₋₄(y) at n ≡ 3 mod 8
    (159) p ≡ 3 mod 8 prime, b odd, T = Σ k (k/p) e^(2πik²τ):  T² = iχ₋₄(y) m² θ₄(√−2)⁶ λ³/4 with m an odd integer, and
          |L(φ, 2)| = 32√2 π² |T|²/(2^(3f/4) p³) for φ((β)) = ε_E ε₋₁(β) (Nβ/p) β³ of conductor (√−2)^f (p)

Ш is the analytic order of Ш(E^(−n)), and c is the product of its Tamagawa numbers at the p | n, which the script reads
from PARI. ε_E and ε₋₁ are the characters of laws (77)–(80). θ₄(√−2)² = 2 |η(√−2)|².

Controls: in (157), λ̄ for λ, and no unit; in (158), θ at b even for n ≡ 1 mod 8, Θ_n at n ≡ 1 mod 8, σ = 1, and λ̄ for
λ; in (159), Ш(E^(−p)) for m², σ = 1, and composite n ≡ 3 mod 8.

usage: uv run --with numpy --with cypari2 python laws/sqrt2.py [--max 1500] [--max-l 1000] [--max4 600] [--jobs 4]
"""

import argparse
import math
import multiprocessing

import numpy as np

import heegner18 as H
from common import isprime, jacobi, squarefree

S2 = math.sqrt(2)
TH2 = 2 * sum(math.exp(-math.pi * S2 * (k + 0.5) ** 2) for k in range(30))            # θ₂(√−2)
TH3 = 1 + 2 * sum(math.exp(-math.pi * S2 * k * k) for k in range(1, 30))             # θ₃(√−2)
TH4 = 1 + 2 * sum((-1) ** k * math.exp(-math.pi * S2 * k * k) for k in range(1, 30))  # θ₄(√−2)
TOL = 1e-8


def chi4(m):
    return 1 if m % 4 == 1 else -1


def moduli(top, composite):
    """odd squarefree n < top, every prime ≡ 1, 3 mod 8, with its primes"""
    for n in range(3, top, 2):
        if isprime(n) == composite or not squarefree(n):
            continue
        fs = [q for q in range(3, n + 1) if n % q == 0 and isprime(q)]
        if all(q % 8 in (1, 3) for q in fs):
            yield n, fs


def roots(n):
    return [b for b in range(n * n) if (b * b + 2) % (n * n) == 0]


def lam(n, b):
    """(x, y) with x + y√−2 of norm n dividing b − √−2, x ≡ 1, 3 mod 8"""
    for y in range(-math.isqrt(n // 2), math.isqrt(n // 2) + 1):
        r = n - 2 * y * y
        x = math.isqrt(r)
        if x * x == r:
            for xx in (x, -x):
                if (xx + y * b) % n == 0 and xx % 8 in (1, 3):
                    return xx, y
    raise ValueError(n, b)


def lift(b, n, mod, res):
    """b + t n² ≡ res mod `mod`"""
    while b % mod != res:
        b += n * n
    return b


def tsum(n, b, chi, wt=0):
    """Σ_k k^wt χ(k) e^(2πik²τ), τ = (b + √−2)/(2n²), χ on k mod n"""
    m2 = 2 * n * n
    k = np.arange(1, 12 * n + 1, dtype=np.int64)
    ch = np.array([chi(j) for j in range(n)], dtype=float)
    ph = (k * k % m2) * (b % m2) % m2
    s = 2 * np.sum(k.astype(float) ** wt * ch[k % n] * np.exp(2j * np.pi * ph / m2)
                   * np.exp(-math.pi * S2 * k.astype(float) ** 2 / (n * n)))
    return complex(s + (chi(0) if wt == 0 else 0))


def rsum(n, b, chi):
    """Σ_(k odd) χ(|k|) e^(πik²w/4), w = (b + √−2)/n²"""
    den = 8 * n * n
    k = np.arange(1, 24 * n + 1, 2, dtype=np.int64)
    ch = np.array([chi(int(j)) for j in k], dtype=float)
    ph = (k * k % den) * (b % den) % den
    decay = np.exp(-2 * math.pi * S2 * k.astype(float) ** 2 / den)
    return complex(2 * np.sum(ch * np.exp(2j * np.pi * ph / den) * decay))


def close(a, b):
    return abs(a - b) < TOL * max(1.0, abs(b))


def law157(n):
    """(157) at every b mod 2n² and the θ₂ line at every b mod n², with the two controls"""
    out = dict(n=0, ok=0, conj=0, bare=0)
    for b0 in roots(n):
        x, y = lam(n, b0)
        L, Lc = complex(x, y * S2), complex(x, -y * S2)
        for b in (b0, b0 + n * n):
            v = tsum(n, b, lambda k: 1)
            if b % 2 == 0:
                u, base = (1 if n % 8 == 1 else -1j * chi4(x * y)), TH3
            else:
                u, base = ((-1) ** (y // 2) if n % 8 == 1 else 1), TH4
            out["n"] += 1
            out["ok"] += close(v, u * L * base)
            out["conj"] += close(v, u * Lc * base)
            out["bare"] += close(v, L * base)
        v = rsum(n, lift(b0, n, 8, 0), lambda k: 1)
        u = 1 if n % 8 == 1 else 1j * chi4(x * y)
        out["n"] += 1
        out["ok"] += close(v, u * L * TH2)
        out["conj"] += close(v, u * Lc * TH2)
        out["bare"] += close(v, L * TH2)
    return out


def law158(task):
    """(158) at every b mod n²: the L-value line and the square line, with the controls"""
    import cypari2
    n, fs = task
    pari = cypari2.Pari()
    pari.allocatemem(10**9, silent=True)
    pari(f"E = ellinit([0, -4*{n}, 0, 2*{n}^2, 0]); L = lfun(E, 1); B = ellbsd(E)")
    Lv = float(pari("L"))
    sha = float(pari("L / B"))
    c = math.prod(int(pari(f"elllocalred(E, {q})[4]")) for q in fs)
    out = dict(n=n, k=len(fs), Lv=Lv, sha=round(sha), sha_err=abs(sha - round(sha)), c=c,
               c_ok=c == 4 ** sum(q % 8 == 1 for q in fs) * 2 ** sum(q % 8 == 3 for q in fs),
               rows=0, line=0, zero=0, square=0, sq_bare=0, sq_conj=0, ctl_line=0, ctl_line_n=0)
    one = n % 8 == 1
    for b0 in roots(n)[: 2 ** (len(fs) - 1)]:
        x, y = lam(n, b0)
        L, Lc = complex(x, y * S2), complex(x, -y * S2)
        if one:
            v = tsum(n, lift(b0, n, 2, 1), lambda k: jacobi(k, n))
            s = (-1) ** ((n - 1) // 8)
            ctl = [tsum(n, lift(b0, n, 2, 0), lambda k: jacobi(k, n)),
                   rsum(n, lift(b0, n, 8, 0), lambda k: jacobi(n, k))]
        else:
            v = rsum(n, lift(b0, n, 8, 0), lambda k: jacobi(n, k))
            s = -1j * chi4(y)
            ctl = []
        out["rows"] += 1
        if Lv < 1e-6:
            out["zero"] += abs(v) < 1e-7
            continue
        out["line"] += close(Lv, math.pi * abs(v) ** 2 / (2 ** 0.75 * n))
        for t in ctl:
            out["ctl_line_n"] += 1
            out["ctl_line"] += close(Lv, math.pi * abs(t) ** 2 / (2 ** 0.75 * n))
        k = c * round(sha) * TH4 ** 2
        out["square"] += close(v * v, s * k * L)
        out["sq_bare"] += close(v * v, k * L)
        out["sq_conj"] += close(v * v, s * k * Lc)
    return out


def law159(task):
    """(159) at a prime p ≡ 3 mod 8, or the control at composite n"""
    n, fs = task
    H.init()
    t, f = H.series(True)["-1"]
    b0 = roots(n)[0]
    x, y = lam(n, b0)
    T = tsum(n, lift(b0, n, 2, 1), lambda k: jacobi(k, n), wt=1)
    m = abs(T) / (TH4 ** 3 * n ** 0.75 / 2)
    rs = []
    for q in fs:
        rs += [b0 % q, (-b0) % q]
    Lw4 = abs(H.lval(fs + fs, rs, t, f, j=1))
    pred = 32 * S2 * math.pi ** 2 * abs(T) ** 2 / (2 ** (0.75 * f) * n ** 3)
    L = complex(x, y * S2)
    res = dict(n=n, m=m, m_err=abs(m - round(m)), odd=round(m) % 2 == 1, value=close(Lw4, pred),
               phase=close(T * T, 1j * chi4(y) * round(m) ** 2 * TH4 ** 6 * L ** 3 / 4),
               phase_bare=close(T * T, round(m) ** 2 * TH4 ** 6 * L ** 3 / 4), f=f)
    if len(fs) == 1:
        import cypari2
        pari = cypari2.Pari()
        pari(f"E = ellinit([0, -4*{n}, 0, 2*{n}^2, 0]); s = lfun(E, 1) / ellbsd(E)")
        res["sha"] = round(float(pari("s")))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1500)
    ap.add_argument("--max-l", type=int, default=1000)
    ap.add_argument("--max4", type=int, default=600)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    H.init()
    print(f"# θ₄(√−2)² − 2|η(√−2)|² = {TH4 ** 2 - 2 * H.ETA2:.1e}")

    tot = dict(n=0, ok=0, conj=0, bare=0)
    nmods = 0
    for comp in (False, True):
        for n, _ in moduli(args.max, comp):
            r = law157(n)
            nmods += 1
            for key in tot:
                tot[key] += r[key]
    print(f"(157) {nmods} n below {args.max:,}, primes and composite, every b: {tot['ok']} of {tot['n']}; "
          f"λ̄ for λ (control): {tot['conj']}; no unit (control): {tot['bare']}")

    tasks = [t for comp in (False, True) for t in moduli(args.max_l, comp)][::-1]
    with multiprocessing.Pool(args.jobs) as pool:
        rows = pool.map(law158, tasks, chunksize=1)
    rows.sort(key=lambda r: r["n"])
    for cls in (1, 3):
        rs = [r for r in rows if r["n"] % 8 == cls]
        live = [r for r in rs if r["Lv"] >= 1e-6]
        pr = sum(r["k"] == 1 for r in rs)
        g = {k: sum(r[k] for r in rs) for k in ("rows", "line", "zero", "square", "sq_bare", "sq_conj", "ctl_line",
                                                  "ctl_line_n")}
        nz = sum(r["rows"] for r in live)
        top = max(r["sha"] for r in rs)
        print(f"(158) n ≡ {cls} mod 8 below {args.max_l:,}: {len(rs)} n ({pr} prime), {g['rows']} (n, b); Ш within "
              f"{max(r['sha_err'] for r in rs):.1e} of an integer, largest {top}; c = 4^k₁ 2^k₃ at "
              f"{sum(r['c_ok'] for r in rs)} of {len(rs)}")
        print(f"      L line at {g['line']} of {nz}; ϑ = 0 at {g['zero']} of the {g['rows'] - nz} (n, b) with L = 0; "
              f"square line at {g['square']} of {nz}; σ = 1 (control): {g['sq_bare']}; λ̄ (control): {g['sq_conj']}"
              + (f"; θ at b even and Θ_n in the L line (control): {g['ctl_line']} of {g['ctl_line_n']}" if cls == 1
                 else ""))

    prs = [(p, [p]) for p in range(3, args.max4) if isprime(p) and p % 8 == 3]
    comps = [(n, fs) for n, fs in moduli(min(args.max4, 400), True) if n % 8 == 3]
    with multiprocessing.Pool(args.jobs) as pool:
        r4 = pool.map(law159, prs[::-1] + comps, chunksize=1)
    pr4 = [r for r in r4 if r["n"] in dict(prs)]
    cp4 = [r for r in r4 if r["n"] not in dict(prs)]
    ms = sorted({round(r["m"]) for r in pr4})
    print(f"(159) {len(pr4)} primes p ≡ 3 mod 8 below {args.max4:,}: m within {max(r['m_err'] for r in pr4):.1e} of an "
          f"integer, odd at {sum(r['odd'] for r in pr4)}, values {ms[:12]}…; L(φ, 2) line at "
          f"{sum(r['value'] for r in pr4)}; square line at {sum(r['phase'] for r in pr4)}; "
          f"f = {sorted({r['f'] for r in pr4})}")
    print(f"      m² = Ш(E^(−p)) (control): {sum(round(r['m']) ** 2 == r['sha'] for r in pr4)}; σ = 1 (control): "
          f"{sum(r['phase_bare'] for r in pr4)}; the L(φ, 2) line at composite n ≡ 3 mod 8 below 400 (control): "
          f"{sum(r['value'] for r in cp4)} of {len(cp4)}")


if __name__ == "__main__":
    main()
