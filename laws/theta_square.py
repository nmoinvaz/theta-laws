"""Law (189): the squares of the theta values of laws (176) and (177), with their phase, at φ = (·/n) over the six
fields Q(√−d) of class number 1 where 2 is not ramified: d = 7, where 2 splits, and d = 11, 19, 43, 67, 163, where it
is inert.

Let E be Gross's curve A(d) of law (187), ω its real period, n odd and squarefree with every prime split in K, and
B = Ш·∏ c_ℓ/|E_tors|² of the twist E^(n*), n* = (−1/n)·n.

d = 7, n ≡ 1 mod 4: b² ≡ −7 mod 16n², τ = (b + √−7)/(8n²), θ_n(τ) = Σ_(k ∈ Z) (k/n)·e^(2πik²τ), λ = x + y√−7 the
divisor of b − √−7 of norm n, and ϖ the prime over 2 dividing (b − √−7)/2. Then

    (189) θ_n(τ)² = χ₋₄(x + y)·ζ₈^(χ₋₄(b))·ϖ·(7^(1/4)·ω/π)·B·λ

d inert, n ≡ 3 mod 4: b odd with b² ≡ −d mod 4n², τ = (b + √−d)/(16n²), ϑ_n(τ) = Σ_k (−4/k)·(k/n)·e^(2πik²τ), and
λ = (a + c√−d)/2 the divisor of (b − √−d)/2 of norm n with (2a/d) = 1. Then

    (189) ϑ_n(τ)² = (d·ac/n)·ζ₈^(b + 2)·(ω/(π·d^(1/4)))·B·λ

The signs χ₋₄(x + y) and (d·ac/n) are those of (186) and (187), so with them the sign cancels:

    θ_n(τ)²·∏_P (x(P) − 7) = ζ₈^(χ₋₄(b))·ϖ·(7^(1/4)·ω/π)·B·(4√−7)^m
    ϑ_n(τ)⁶·∏_P ℘′(P)² = ζ₈^(3b + 6)·(ω/(π·d^(1/4)))³·B³·(d√−d)^m

At the other parity of n both theta values vanish, as the summand is odd in k.

Checks: B an integer at every n below the bounds, both primes over each p, every b; B = Ш·∏ c_ℓ/|E_tors|² by PARI
below PARI_TOP.

Controls, counted where they predict a different value: λ̄ for λ, −1 for the sign, ϖ̄ for ϖ and ζ₈^(−χ₋₄(b)) at
d = 7, sign 1 at the inert fields and ζ₈^b for ζ₈^(b + 2); Ш and the Tamagawa numbers of E^(−n*).

usage: uv run --with numpy --with cypari2 python laws/theta_square.py
"""

import cmath
import itertools
import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from cm_division import setup  # noqa: E402
from common import isprime, jacobi  # noqa: E402

DS = (7, 11, 19, 43, 67, 163)
TOP_P = {7: 3000, 11: 2000, 19: 2000, 43: 2000, 67: 2000, 163: 2000}
TOP_N = 12000
PARI_TOP = 2500
Z8 = cmath.exp(1j * math.pi / 4)


def chi4(x):
    return 1 if x % 4 == 1 else -1


def moduli(d):
    """n with the right parity: primes and products of two, every prime split and prime to 2d"""
    ps = [p for p in range(3, TOP_P[d]) if isprime(p) and p != d and jacobi(-d, p) == 1]
    want = 1 if d == 7 else 3
    out = [[p] for p in ps if p % 4 == want]
    out += [list(q) for q in itertools.combinations(ps, 2) if q[0] * q[1] < TOP_N and q[0] * q[1] % 4 == want]
    return out


def lift(s, d, q):
    """the root of x² ≡ −d mod q above s, by Newton's method"""
    while True:
        x = (s - (s * s + d) * pow(2 * s, -1, q)) % q
        if x == s:
            return s
        s = x


def roots(n, d):
    """b mod 8n² with b² ≡ −7 mod 16n² at d = 7, odd b mod 4n² with b² ≡ −d mod 4n² otherwise"""
    ps = [p for p in range(3, n + 1) if n % p == 0 and isprime(p)]
    qs = [p ** (2 * next(e for e in range(1, n) if n % p ** (e + 1))) for p in ps]
    per = []
    for p, q in zip(ps, qs):
        r = next(r for r in range(p) if (r * r + d) % p == 0)
        per.append([lift(s, d, q) for s in (r, p - r)])
    m2, top = (16, 8 * n * n) if d == 7 else (4, 4 * n * n)
    out = set()
    for combo in itertools.product(*per):
        for r2 in range(1, m2, 2):
            if (r2 * r2 + d) % m2:
                continue
            mods, rs = [m2] + qs, [r2] + list(combo)
            M = math.prod(mods)
            out.add(sum(r * (M // q) * pow(M // q, -1, q) for r, q in zip(rs, mods)) % M % top)
    return sorted(out)


def divisor(n, b, d):
    """λ of norm n with λ | b − √−d: (x, y) for x + y√−7, (a, c) for (a + c√−d)/2 with (2a/d) = 1"""
    if d == 7:
        for y in range(-math.isqrt(n // 7) - 1, math.isqrt(n // 7) + 2):
            x = math.isqrt(max(n - 7 * y * y, 0))
            if x * x + 7 * y * y == n and (x + y * b) % n == 0:
                return x, y
            if x * x + 7 * y * y == n and (-x + y * b) % n == 0:
                return -x, y
    top = 2 * math.isqrt(4 * n // d) + 2
    for c in range(-top, top + 1):
        a = math.isqrt(max(4 * n - d * c * c, 0))
        for aa in (a, -a):
            if aa * aa + d * c * c == 4 * n and (aa + c * b) % (2 * n) == 0:
                s = jacobi(2 * aa % d, d)
                return s * aa, s * c
    raise ValueError((n, b, d))


def theta(n, b, d):
    m = 16 * n * n
    k = np.arange(-8 * n - 10, 8 * n + 11)
    kk = k.tolist()
    ch = np.array([jacobi(t % n, n) for t in kk], dtype=float)
    if d == 7:
        ph = np.array([2 * t * t * b % m for t in kk], dtype=float)
        g = np.exp(-2 * np.pi * k.astype(float) ** 2 * math.sqrt(7) / (8 * n * n))
    else:
        ch *= np.where(k % 2 == 0, 0, np.where(k % 4 == 1, 1, -1))
        ph = np.array([t * t * b % m for t in kk], dtype=float)
        g = np.exp(-2 * np.pi * k.astype(float) ** 2 * math.sqrt(d) / m)
    return np.sum(ch * np.exp(2j * np.pi * ph / m) * g)


def bsd(pari, e, t):
    Et = pari.ellinit(pari.elltwist(e, t if t % 4 in (0, 1) else 4 * t))
    L = float(pari.lfun(Et, 1))
    sha = L / float(pari.ellbsd(Et)) if abs(L) > 1e-12 else 0.0
    return sha * int(pari.ellglobalred(Et)[2]) / int(pari.elltors(Et)[0]) ** 2


def run(job):
    try:
        return check(job)
    except cypari2.PariError as ex:
        raise RuntimeError(f"{job}: {ex}") from None


def check(job):
    d, ps = job
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9, silent=True)
    pari.set_real_precision(40)
    e, *_ = setup(pari, d)
    w = complex(pari("E.omega[1]"))
    assert abs(w.imag) < 1e-30 and w.real > 0
    w = w.real
    n = math.prod(ps)
    nstar = n if n % 4 == 1 else -n
    keys = ("rows", "int", "zero", "bsd", "bsd_n", "bsd_ctl", "bsd_cn", "ok", "neg", "bar", "bar_n", "alt", "alt_n")
    c = dict.fromkeys(keys, 0)
    h = h2 = None
    if n < PARI_TOP:
        h, h2 = bsd(pari, e, nstar), bsd(pari, e, -nstar)
    for b in roots(n, d):
        v = theta(n, b, d) ** 2
        u, t = divisor(n, b, d)
        if d == 7:
            lam = complex(u, t * math.sqrt(7))
            pw = complex(0.5, math.sqrt(7) / 2)
            pw = pw if (b - 3) % 8 == 0 else pw.conjugate()
            assert ((b - 3) % 8 == 0) or ((b - 5) % 8 == 0)
            unit = chi4(u + t) * Z8 ** chi4(b) * pw * 7 ** 0.25 * w / math.pi
            alts = [chi4(u + t) * Z8 ** (-chi4(b)) * pw * 7 ** 0.25 * w / math.pi,
                    chi4(u + t) * Z8 ** chi4(b) * pw.conjugate() * 7 ** 0.25 * w / math.pi]
        else:
            lam = complex(u, t * math.sqrt(d)) / 2
            s = jacobi(d * u * t % n, n)
            unit = s * Z8 ** (b + 2) * w / (math.pi * d ** 0.25)
            alts = [Z8 ** (b + 2) * w / (math.pi * d ** 0.25), s * Z8 ** b * w / (math.pi * d ** 0.25)]
        B = v / (unit * lam)
        c["rows"] += 1
        ib = round(B.real)
        integral = abs(B.imag) < 1e-6 * max(1, abs(B)) and abs(B.real - ib) < 1e-6 * max(1, abs(B)) and ib >= 0
        c["int"] += integral
        if abs(v) < 1e-9:
            c["zero"] += 1
            continue
        if h is not None:
            c["bsd_n"] += 1
            c["bsd"] += abs(B - h) < 1e-6 * max(1, h)
            if abs(h - h2) > 1e-6:
                c["bsd_cn"] += 1
                c["bsd_ctl"] += abs(B - h2) < 1e-6 * max(1, h2)
        if not integral:
            continue
        c["ok"] += 1
        c["neg"] += abs(v + unit * lam * ib) < 1e-6 * abs(v)
        bar = unit * lam.conjugate() * ib
        if abs(bar - v) > 1e-6 * abs(v):
            c["bar_n"] += 1
            c["bar"] += abs(bar - v) < 1e-6 * abs(v)
        for alt in alts:
            if abs(alt - unit) > 1e-9:
                c["alt_n"] += 1
                c["alt"] += abs(alt * lam * ib - v) < 1e-6 * abs(v)
    return d, n, c


def main():
    jobs = [(d, ps) for d in DS for ps in moduli(d)]
    tot = {d: {} for d in DS}
    count = {d: [0, 0, 0] for d in DS}
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for d, n, c in pool.imap_unordered(run, jobs, chunksize=4):
            count[d][0 if isprime(n) else 1] += 1
            count[d][2] = max(count[d][2], n)
            for key, v in c.items():
                tot[d][key] = tot[d].get(key, 0) + v
    for d in DS:
        t = tot[d]
        side = "n ≡ 1 mod 4, E^(n)" if d == 7 else "n ≡ 3 mod 4, E^(−n)"
        print(f"d = {d} ({side}): {count[d][0]} primes below {TOP_P[d]:,}, {count[d][1]} n with two primes, up to "
              f"{count[d][2]:,}; {t['rows']} (n, b)")
        print(f"  B a nonnegative integer at {t['int']} of {t['rows']}, 0 at {t['zero']}")
        print(f"  by PARI below {PARI_TOP:,}: B = Ш·∏c_ℓ/|E_tors|² at {t['bsd']} of {t['bsd_n']}; the other twist "
              f"(control) at {t['bsd_ctl']} of {t['bsd_cn']}")
        print(f"  controls at the {t['ok']} nonzero: −1 for the sign at {t['neg']}, λ̄ for λ at {t['bar']} of "
              f"{t['bar_n']}, the two other units at {t['alt']} of {t['alt_n']}", flush=True)


if __name__ == "__main__":
    main()
