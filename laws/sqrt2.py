"""Laws 157–159, 163 and 164: theta values at the CM points of Q(√−2) as square roots of central values, with phases.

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
    (159) n ≡ 3 mod 8, b odd, T = Σ k (k/n) e^(2πik²τ):  T² = iχ₋₄(y) m² θ₄(√−2)⁶ λ³/4 with m an integer, odd at
          primes, and |L(φ, 2)| = 32√2 π² |T|²/(2^(3f/4) n³) for φ((β)) = ε_E ε₋₁(β) (Nβ/n) β³ of conductor (√−2)^f (n)
    (163) n ≡ 1 mod 8, b ≡ 0 mod 8, T' = Σ_(k odd) k χ₋₄(k) (n/|k|) e^(πik²w/4):  T'² = σ 2 m² θ₄(√−2)⁶ λ³ with m an
          integer and σ = (−1)^((n−1)/8), and |L(φ', 2)| = π² |T'|²/(2^(1/4) n³) for φ'((β)) = ε_E ε₁(β) (Nβ/n) β³ of
          conductor (√−2)⁵ (n)
    (164) ∂ϑ² = σ c m² θ₄(√−2)¹⁰ λ⁵/512 with ϑ, σ and c of (158) and m an integer, and
          |L(φ'', 3)| = 2^(21/4) π³ |∂ϑ|²/n⁵ for φ''((β)) = ε_E ε(β) (Nβ/n) β⁵, ε = ε₋₁ at n ≡ 1 and ε₁ at n ≡ 3 mod 8,
          where ∂ = (1/2πi) d/dw − 1/(8π Im w) is the Maass derivative of weight 1/2 in w, θ(τ) read as a function of
          w = 2τ

Ш is the analytic order of Ш(E^(−n)), and c is the product of its Tamagawa numbers at the p | n, which the script reads
from PARI. ε_E and ε₋₁ are the characters of laws (77)–(80). θ₄(√−2)² = 2 |η(√−2)|².

Controls: in (157), λ̄ for λ, and no unit; in (158), θ at b even for n ≡ 1 mod 8, Θ_n at n ≡ 1 mod 8, σ = 1, and λ̄ for
λ; in (159), Ш(E^(−p)) for m² at primes, and σ = 1; in (163), σ = 1, λ̄ for λ and odd b in the square line, and
(159)'s φ, of root number −1, in the L line; in (164), σ = 1 and λ̄ for λ in the square line, the holomorphic
derivative (1/2πi) dϑ/dw in the L line, and the other seven characters ε_E^(0,1) ε(β) (Nβ/n) β⁵ in the L line.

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


def dsum(n, b, ks, coef, den):
    """2 Σ_(k ∈ ks) a(k) (k²/den − t) e(k²w/den) and the same without t, w = (b + √−2)/n², t = 1/(8π Im w)"""
    mod = den * n * n
    ph = (ks * ks % mod) * (b % mod) % mod
    nu = ks.astype(float) ** 2 / den
    terms = 2 * coef * np.exp(2j * np.pi * ph / mod) * np.exp(-2 * math.pi * S2 * nu / (n * n))
    t = n * n / (8 * math.pi * S2)
    return complex(np.sum(terms * (nu - t))), complex(np.sum(terms * nu))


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


def ideal_n(n, fs, b):
    """the primes and roots of (n) = Π 𝔭 𝔭̄ for lval, each prime with its own root of −2"""
    ps, rs = [], []
    for q in fs:
        ps += [q, q]
        rs += [b % q, (-b) % q]
    return ps, rs


def law159(task):
    """(159) at squarefree n ≡ 3 mod 8, at every b"""
    n, fs = task
    H.init()
    t, f = H.series(True)["-1"]
    bs = roots(n)
    Lw4 = abs(H.lval(*ideal_n(n, fs, bs[0]), t, f, j=1))
    res = dict(n=n, k=len(fs), f=f, rows=0, m_err=0.0, odd=0, value=0, phase=0, phase_bare=0, ms=[])
    for b0 in bs:
        x, y = lam(n, b0)
        T = tsum(n, lift(b0, n, 2, 1), lambda k: jacobi(k, n), wt=1)
        m = abs(T) / (TH4 ** 3 * n ** 0.75 / 2)
        pred = 32 * S2 * math.pi ** 2 * abs(T) ** 2 / (2 ** (0.75 * f) * n ** 3)
        L = complex(x, y * S2)
        res["rows"] += 1
        res["m_err"] = max(res["m_err"], abs(m - round(m)))
        res["odd"] += round(m) % 2 == 1
        res["ms"].append(round(m))
        res["value"] += close(Lw4, pred)
        res["phase"] += close(T * T, 1j * chi4(y) * round(m) ** 2 * TH4 ** 6 * L ** 3 / 4)
        res["phase_bare"] += close(T * T, round(m) ** 2 * TH4 ** 6 * L ** 3 / 4)
    if len(fs) == 1:
        import cypari2
        pari = cypari2.Pari()
        pari(f"E = ellinit([0, -4*{n}, 0, 2*{n}^2, 0]); s = lfun(E, 1) / ellbsd(E)")
        res["sha"] = round(float(pari("s")))
    return res


def law163(task):
    """(163) at squarefree n ≡ 1 mod 8, at every b"""
    n, fs = task
    H.init()
    t, f = H.series(True)["1"]
    t0, f0 = H.series(True)["-1"]
    bs = roots(n)
    Lw4 = abs(H.lval(*ideal_n(n, fs, bs[0]), t, f, j=1))
    L159 = abs(H.lval(*ideal_n(n, fs, bs[0]), t0, f0, j=1))
    sig = (-1) ** ((n - 1) // 8)

    def tp(b):
        return rsum(n, b, lambda k: k * chi4(k) * jacobi(n, k))

    res = dict(n=n, k=len(fs), f=f, rows=0, m_err=0.0, value=0, phase=0, zero=0, odd=0, ctl_sig=0, ctl_conj=0,
               ctl_odd=0, ctl_l159=0, ms=[])
    for b0 in bs:
        x, y = lam(n, b0)
        T = tp(lift(b0, n, 8, 0))
        To = tp(lift(b0, n, 2, 1))
        m = abs(T) / (S2 * TH4 ** 3 * n ** 0.75)
        L, Lb = complex(x, y * S2), complex(x, -y * S2)
        sq = 2 * round(m) ** 2 * TH4 ** 6
        pred = math.pi ** 2 * abs(T) ** 2 / (2 ** 0.25 * n ** 3)
        res["rows"] += 1
        res["m_err"] = max(res["m_err"], abs(m - round(m)))
        res["ms"].append(round(m))
        res["value"] += close(Lw4, pred)
        res["phase"] += close(T * T, sig * sq * L ** 3)
        res["odd"] += round(m) % 2 == 1
        if round(m) == 0:
            res["zero"] += 1
            continue
        res["ctl_sig"] += close(T * T, sq * L ** 3)
        res["ctl_conj"] += close(T * T, sig * sq * Lb ** 3)
        res["ctl_odd"] += close(To * To, sig * sq * L ** 3)
        res["ctl_l159"] += close(L159, pred)
    return res


def law164(task):
    """(164) at squarefree n ≡ 1, 3 mod 8, at every b"""
    n, fs = task
    H.init()
    u = "-1" if n % 8 == 1 else "1"
    t, f = H.series(True)[u]
    args = ideal_n(n, fs, roots(n)[0])
    Lv, rn = H.lval(*args, t, f, phase=True, j=2)
    Lv = abs(Lv)
    others = [abs(H.lval(*args, *H.series(odd)[v], j=2)) for odd in (True, False) for v in H.U
              if (odd, v) != (True, u)]
    c = math.prod(4 if q % 8 == 1 else 2 for q in fs)
    if n % 8 == 1:
        ks = np.arange(1, 12 * n + 1, dtype=np.int64)
        tab = np.array([jacobi(j, n) for j in range(n)], dtype=float)
        coef, den = tab[ks % n], 2
    else:
        ks = np.arange(1, 24 * n + 1, 2, dtype=np.int64)
        coef, den = np.array([jacobi(n, int(j)) for j in ks], dtype=float), 8
    res = dict(n=n, k=len(fs), f=f, rn=round(rn.real), rows=0, m_err=0.0, value=0, phase=0, zero=0, odd=0,
               ctl_sig=0, ctl_conj=0, live=0, ctl_hol=0, ctl_char=0, ms=[])
    for b0 in roots(n):
        x, y = lam(n, b0)
        b = lift(b0, n, 2, 1) if n % 8 == 1 else lift(b0, n, 8, 0)
        D, Dh = dsum(n, b, ks, coef, den)
        sig = (-1) ** ((n - 1) // 8) if n % 8 == 1 else -1j * chi4(y)
        m = abs(D) * math.sqrt(512 / c) / (TH4 ** 5 * n ** 1.25)
        L, Lb = complex(x, y * S2), complex(x, -y * S2)
        sq = c * round(m) ** 2 * TH4 ** 10 / 512
        pred = 2 ** 5.25 * math.pi ** 3 * abs(D) ** 2 / n ** 5
        res["rows"] += 1
        res["m_err"] = max(res["m_err"], abs(m - round(m)))
        res["ms"].append(round(m))
        res["value"] += close(Lv, pred)
        res["phase"] += close(D * D, sig * sq * L ** 5)
        res["odd"] += round(m) % 2 == 1
        if abs(D - Dh) > TOL * abs(D):                                   # ϑ ≠ 0, else ∂ϑ is holomorphic
            res["live"] += 1
            res["ctl_hol"] += close(Lv, 2 ** 5.25 * math.pi ** 3 * abs(Dh) ** 2 / n ** 5)
        if round(m) == 0:
            res["zero"] += 1
            continue
        res["ctl_sig"] += close(D * D, sq * L ** 5)
        res["ctl_conj"] += close(D * D, sig * sq * Lb ** 5)
        res["ctl_char"] += sum(close(v, pred) for v in others)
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

    tasks = [t for comp in (False, True) for t in moduli(args.max4, comp)][::-1]
    with multiprocessing.Pool(args.jobs) as pool:
        r4 = pool.map(law159, [t for t in tasks if t[0] % 8 == 3], chunksize=1)
        r5 = pool.map(law163, [t for t in tasks if t[0] % 8 == 1], chunksize=1)
        r6 = pool.map(law164, tasks, chunksize=1)
    for name, rr in (("(159)", r4), ("(163)", r5)):
        pr = [r for r in rr if r["k"] == 1]
        rows = sum(r["rows"] for r in rr)
        ms = sorted({m for r in pr for m in r["ms"]})
        cls = 3 if name == "(159)" else 1
        print(f"{name} n ≡ {cls} mod 8 below {args.max4:,}: {len(rr)} n ({len(pr)} prime), {rows} (n, b); m within "
              f"{max(r['m_err'] for r in rr):.1e} of an integer, m at primes {ms[:12]}…; L(φ, 2) line at "
              f"{sum(r['value'] for r in rr)} of {rows}; square line at {sum(r['phase'] for r in rr)}; "
              f"f = {sorted({r['f'] for r in rr})}")
        if name == "(159)":
            print(f"      m odd at {sum(r['odd'] for r in pr)} of the {sum(r['rows'] for r in pr)} at primes and "
                  f"{sum(r['odd'] for r in rr if r['k'] > 1)} of the {rows - sum(r['rows'] for r in pr)} at composite "
                  f"n; m² = Ш(E^(−p)) at primes (control): "
                  f"{sum(r['rows'] for r in pr if r['ms'][0] ** 2 == r['sha'])}; σ = 1 (control): "
                  f"{sum(r['phase_bare'] for r in rr)}")
        else:
            zero = sum(r["zero"] for r in rr)
            print(f"      T' = 0 = L at {zero} (n, b); m odd at {sum(r['odd'] for r in rr if r['k'] == 1)} of the "
                  f"{sum(r['rows'] for r in pr)} at primes and {sum(r['odd'] for r in rr if r['k'] > 1)} of the "
                  f"{rows - sum(r['rows'] for r in pr)} at composite n; of the {rows - zero} with T' ≠ 0: "
                  f"σ = 1 (control): {sum(r['ctl_sig'] for r in rr)}; λ̄ (control): "
                  f"{sum(r['ctl_conj'] for r in rr)}; b odd (control): {sum(r['ctl_odd'] for r in rr)}; "
                  f"(159)'s φ in the L line (control): {sum(r['ctl_l159'] for r in rr)}")
    for cls in (1, 3):
        rr = [r for r in r6 if r["n"] % 8 == cls]
        pr = [r for r in rr if r["k"] == 1]
        rows = sum(r["rows"] for r in rr)
        zero = sum(r["zero"] for r in rr)
        ms = sorted({m for r in pr for m in r["ms"]})
        print(f"(164) n ≡ {cls} mod 8 below {args.max4:,}: {len(rr)} n ({len(pr)} prime), {rows} (n, b); root number "
              f"+1 at {sum(r['rn'] == 1 for r in rr)}; m within {max(r['m_err'] for r in rr):.1e} of an integer, m at "
              f"primes {ms[:12]}…; L(φ'', 3) line at {sum(r['value'] for r in rr)} of {rows}; square line at "
              f"{sum(r['phase'] for r in rr)}; f = {sorted({r['f'] for r in rr})}")
        print(f"      ∂ϑ = 0 = L at {zero} (n, b); m odd at {sum(r['odd'] for r in pr)} of the "
              f"{sum(r['rows'] for r in pr)} at primes and {sum(r['odd'] for r in rr if r['k'] > 1)} of the "
              f"{rows - sum(r['rows'] for r in pr)} at composite n; holomorphic derivative in the L line (control): "
              f"{sum(r['ctl_hol'] for r in rr)} of the {sum(r['live'] for r in rr)} with ϑ ≠ 0; of the {rows - zero} "
              f"with ∂ϑ ≠ 0: σ = 1 (control): {sum(r['ctl_sig'] for r in rr)}; λ̄ (control): "
              f"{sum(r['ctl_conj'] for r in rr)}; the other seven "
              f"characters in the L line (control): {sum(r['ctl_char'] for r in rr)}")


if __name__ == "__main__":
    main()
