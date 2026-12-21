"""Law (200): over Q(√−2), the theta values of the L lines of law (158) at a character φ of any order m > 2 have a
product over the conjugates of φ that is an integer times a power of θ₄(√−2)²·λ.

Let n be odd and squarefree with every prime ≡ 1 or 3 mod 8, b² ≡ −2 mod n², λ = x + y√−2 the divisor of b − √−2 of
norm n with x ≡ 1 or 3 mod 8, and τ = (b + √−2)/(2n²). Let φ be a character of (Z/n)^× nontrivial at each prime, of
order m > 2, and

    ϑ_φ = θ_φ(τ) = Σ_k φ(k)·e(k²τ) at even φ and odd b,   ϑ_φ = Σ_k (−4/k)·φ(k)·e(k²τ/4) at odd φ and any b,

the theta values of the two L lines of law (158) at φ. The φ^h, h ∈ (Z/m)^×, are the conjugates of φ over K at 8 ∤ m,
and the two orbits over K together at 8 | m, and

    (200) ∏_h ϑ_(φ^h) = T·Q^(φ(m)/2),   Q = θ₄(√−2)²·λ at b odd,   i·θ₄(√−2)²·λ at b even,   T an integer.

At φ = (·/n), (158) is ϑ² = σ·c·Ш·θ₄(√−2)²·λ with σ = ±1 at b odd and −iχ₋₄(y) at b ≡ 0 mod 8: the same Q up to
sign. The sign of T is + at about half the values. The product over one orbit over K at 8 | m, the h ≡ 1, 3 mod 8,
has other phases.

Checks: every prime ≡ 1, 3 mod 8 below 2000 at every order, n < 12,000 with two primes at m ≤ 48, with b odd at both
thetas and b ≡ 0, 2, 4, 6 mod 8 at the odd one; T an integer wherever it is below 10⁷.

Controls, counted where they predict a different value: λ̄ for λ; the i of b even at b odd, and none at b even.

Law (201), that each pair ϑ_ψ·ϑ_ψ̄/(ε·Q) of (200) lies in Z[ζ_m]⁺, and laws (202), (203), (205), (206) and (208) on their
character transform e are checked on the same range by cyclotomic.py, and laws (209) and (210) over the lattices
of index n at every n below TOP_LATTICE.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/sqrt2_orbits.py
"""

import cmath
import itertools
import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import cyclotomic  # noqa: E402
from common import isprime  # noqa: E402
from hexcomposite import crt  # noqa: E402
from theta_square import lift  # noqa: E402

R2 = math.sqrt(2)
TOP_P = 2000
TOP_PAIR = 12000
TOP_PAIR_P = 1000
TOP_M = 48
TOP_LATTICE = 3000
SETTINGS = ((False, 1, 2), (True, 1, 2), (True, 0, 8), (True, 2, 8), (True, 4, 8), (True, 6, 8))


def side(ph, tol=1e-5):
    """1 or −1 when e^(i·ph) is, else 0"""
    t = math.remainder(ph, 2 * math.pi)
    return 1 if abs(t) < tol else -1 if abs(abs(t) - math.pi) < tol else 0


def prim_root(p):
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                              if (p - 1) % q == 0 and isprime(q)))


def point(ps, res, mod, es=None):
    """b with b² ≡ −2 mod n² and b ≡ res mod `mod`, and λ = (x, y), n = ∏ p^e"""
    es = es or [1] * len(ps)
    n = math.prod(p ** e for p, e in zip(ps, es))
    rs, ms = [], [p ** (2 * e) for p, e in zip(ps, es)]
    for p, m in zip(ps, ms):
        r = next(r for r in range(p) if (r * r + 2) % p == 0)
        rs.append(lift(r, 2, m))
    b = crt([crt(rs, ms) if len(ps) > 1 else rs[0], res], [n * n, mod])
    top = math.isqrt(n // 2) + 1
    for y in range(-top, top + 1):
        x2 = n - 2 * y * y
        x = math.isqrt(max(x2, 0))
        if x2 >= 0 and x * x == x2:
            for xx, yy in ((x, y), (-x, -y)):
                if (xx + yy * b) % n == 0 and xx % 8 in (1, 3) and math.gcd(xx, yy) == 1:
                    return b, (xx, yy)
    raise ValueError((ps, b))


def sums(qs, b, four):
    """the sums of the terms of θ, or of Σ (−4/k)·e(k²τ/4), over k mod n = ∏ q, as an array over (k mod q)"""
    n = math.prod(qs)
    k = np.arange(-12 * n - 1, 12 * n + 2, 2) if four else np.arange(-6 * n, 6 * n + 1)
    m = (8 if four else 2) * n * n
    ph = np.array([t * t * b % m for t in k.tolist()], dtype=float)
    t = np.exp(2j * np.pi * ph / m - 2 * np.pi * R2 * k.astype(float) ** 2 / m)
    if four:
        t = t * np.where(k % 4 == 1, 1, -1)
    grid = np.zeros(tuple(qs), dtype=complex)
    np.add.at(grid, tuple(k % q for q in qs), t)
    return grid


def thetas(ps, b, four):
    """θ_φ(τ), or Σ (−4/k)·φ(k)·e(k²τ/4), at every φ = ∏ χ_p^(j_p), as an array over (j_p), and the sums over k mod n"""
    grid = sums(ps, b, four)
    powers = [[pow(prim_root(p), e, p) for e in range(p - 1)] for p in ps]
    return math.prod(p - 1 for p in ps) * np.fft.ifftn(grid[np.ix_(*powers)]), grid


def lattice_only(fac):
    """(209) at n = ∏ p^e in each setting, λ primitive of norm n"""
    ps, es = [p for p, _ in fac], [e for _, e in fac]
    qs = [p ** e for p, e in fac]
    c, rs = Counter(), {}
    for four, res, mod in SETTINGS:
        b, (x, y) = point(ps, res, mod, es)
        lam = complex(x, y * R2)
        unit = 1 if b % 2 else 1j
        line = ("ϑ" if four else "θ") + (", b odd" if b % 2 else f", b ≡ {b % 8} mod 8")
        G = cyclotomic.total_part(sums(qs, b, four), qs, int(four))
        rs[line] = cyclotomic.lattices(c, ("lattice", line), [(G, 1 / (unit * lam * TH4 ** 2))], ps,
                                       [(G, 1 / (unit * lam.conjugate() * TH4 ** 2))], es)
    th = rs.pop("θ, b odd")
    for line, r in rs.items():
        if th is not None and r is not None:
            c[("θ", line, "n")] += 1
            c[("θ", line, "mod 4")] += all((x - y) % 4 == 0 for x, y in zip(th, r))
    return c


def run(ps):
    c = Counter()
    divs = [[x for x in range(2, p) if (p - 1) % x == 0] for p in ps]
    top_m = None if len(ps) == 1 else TOP_M
    w = len(ps)
    for four, res, mod in SETTINGS:
        b, (x, y) = point(ps, res, mod)
        TH, grid = thetas(ps, b, four)
        A0 = grid[(0,) * w]
        lam = complex(x, y * R2)
        unit = 1 if b % 2 else 1j
        line = ("ϑ" if four else "θ") + (", b odd" if b % 2 else f", b ≡ {b % 8} mod 8")
        q = unit * lam * TH4 ** 2
        if w == 1:
            p = ps[0]
            beta = [TH[(j,)] * TH[((-j) % (p - 1),)] / q for j in range(p - 1)]
            rule = tuple(2 if p % 8 == 3 else 0 if any(math.isqrt(p - k * z * z) ** 2 == p - k * z * z
                                                       for z in range(1, math.isqrt(p // k) + 1)) else -4
                         for k in (32, 64))
            e0 = None if four else 2 * A0 * TH[(0,)] / q
            cyclotomic.ring(c, (w, line), beta, p, int(four), e0, rule)
            eta = 1 if b % 4 in (1, 2) or not four else -1
            cyclotomic.conductor(c, (w, line), [z * eta for z in beta], p, prim_root(p), x * x + 2 * y * y, x, y,
                                 int(four), 4, e0=e0)
            if four:
                chi = y % 2 * (2 if b % 4 in (1, 2) else -2) * (1 if x * y % 4 == 1 else -1)
                cyclotomic.first(c, (w, line), beta, p, chi, -chi)
        else:
            neg = TH[tuple(np.ix_(*[(-np.arange(s)) % s for s in TH.shape]))]
            cyclotomic.ring_composite(c, (w, line), TH * neg / q, ps, int(four))
        for ds in itertools.product(*divs):
            m = math.lcm(*ds)
            if m == 2 or (top_m and m > top_m):
                continue
            G = [h for h in range(1, m) if math.gcd(h, m) == 1]
            half = len(G) // 2
            for As in itertools.product(*[[a for a in range(1, q) if math.gcd(a, q) == 1] for q in ds]):
                orbit = [tuple(a * h % q for a, q in zip(As, ds)) for h in G]
                if min(orbit) != As:
                    continue
                js = [tuple(o * (p - 1) // q for o, p, q in zip(oo, ps, ds)) for oo in orbit]
                if sum(js[0]) % 2 != int(four):
                    continue
                vals = [TH[j] for j in js]
                c[(w, line, "n")] += 1
                if any(abs(v) < 1e-9 for v in vals):
                    continue
                c[(w, line, "nz")] += 1
                sv = sum(cmath.phase(v) for v in vals)
                st = side(sv - half * cmath.phase(unit * lam))
                lt = sum(math.log(abs(v)) for v in vals) - half * math.log(abs(lam))
                lt -= half * 2 * math.log(abs(TH4))
                T = st * math.exp(lt) if lt < math.log(1e7) else None
                good = T is None or abs(T - round(T)) < 1e-3
                c[(w, line, "law")] += st != 0 and good
                c[(w, line, "tested")] += st != 0 and T is not None and good
                c[(w, line, "T>0")] += st > 0
                cyclotomic.pairs(c, (w, line), dict(zip(G, vals)), m, unit * lam * TH4 ** 2)
                if side(half * 2 * cmath.phase(lam)) == 0:
                    c[(w, line, "λ̄ n")] += 1
                    c[(w, line, "λ̄")] += side(sv - half * cmath.phase(unit * lam.conjugate())) != 0
                if half % 2:
                    c[(w, line, "unit n")] += 1
                    alt = lam if b % 2 == 0 else 1j * lam
                    c[(w, line, "unit")] += side(sv - half * cmath.phase(alt)) != 0
    return c


TH4 = sum((-1) ** k * math.exp(-math.pi * R2 * k * k) for k in range(-30, 31))


def lattice_jobs(PR):
    """every n < TOP_LATTICE built from the primes PR, as [(p, e)]"""
    out = []
    for n in range(2, TOP_LATTICE):
        fac = [(p, next(e for e in range(1, n) if n % p ** (e + 1))) for p in PR if n % p == 0]
        if math.prod(p ** e for p, e in fac) == n:
            out.append(fac)
    return out


def main():
    PR = [p for p in range(3, TOP_P) if isprime(p) and p % 8 in (1, 3)]
    pairs = [list(q) for q in itertools.combinations([p for p in PR if p < TOP_PAIR_P], 2) if q[0] * q[1] < TOP_PAIR]
    jobs = [[p] for p in PR if p > 3] + pairs
    tot = Counter()
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for c in pool.imap_unordered(run, jobs, chunksize=2):
            tot.update(c)
        for c in pool.imap_unordered(lattice_only, lattice_jobs(PR), chunksize=4):
            tot.update(c)
    for w, what in ((1, f"primes below {TOP_P:,}, every order"), (2, f"n < {TOP_PAIR:,} with two primes, m ≤ {TOP_M}")):
        print(f"\n{what}:")
        for line in sorted({key[1] for key in tot if key[0] == w}):
            t = Counter({key[2]: v for key, v in tot.items() if key[0] == w and key[1] == line})
            print(f"  {line}: {t['n']} orbits, {t['nz']} nonzero; (200) at {t['law']}; T below 10⁷ an integer at "
                  f"{t['tested']}; T > 0 at {t['T>0']}; controls: λ̄ {t['λ̄']} of {t['λ̄ n']}, the other unit "
                  f"{t['unit']} of {t['unit n']}")
            print("    " + cyclotomic.report(t))
            if t["202 n"]:
                print("    " + cyclotomic.ring_report(t, "e" if w == 1 else "D"))
                if w == 1:
                    if t["208 n"]:
                        print("    " + cyclotomic.p1_report(t, "2 at p ≡ 3 mod 8; 0 at p = x² + 32y², else −4, at "
                                                              "p ≡ 1 mod 8", "x² + 64y² for x² + 32y²"))
                    print("    " + (cyclotomic.moment(t, 64) if "ϑ" in line else cyclotomic.moment(t, 256, old=True)))
                    if t["205 n"]:
                        print("    " + cyclotomic.first_report(t, "0 at even y, else ±2·χ₋₄(xy)", "λ̄ for λ"))
                    print("    " + cyclotomic.conductor_report(t, "η(b)·e" if "ϑ" in line else "e − e_0",
                                                            "4(a² + c²)"))
    print(f"\nevery n < {TOP_LATTICE:,} built from primes ≡ 1, 3 mod 8, the lattices of index n:")
    for line in sorted({key[1] for key in tot if key[0] == "lattice"}):
        t = Counter({k[2]: v for k, v in tot.items() if k[0] == "lattice" and k[1] == line})
        print(f"  {line}: " + (cyclotomic.lattice_report(t, 64) if "ϑ" in line else
                               cyclotomic.lattice_report(t, 256, old=True)))
        print("    " + (cyclotomic.level_report(t, 64) if "ϑ" in line else cyclotomic.level_report(t, 256, old=True)))
        if "ϑ" in line:
            print(f"    (210) at every L, e(L) − e(L_0) the same as θ, b odd, mod 4 at {tot['θ', line, 'mod 4']} of "
                  f"{tot['θ', line, 'n']} n")


if __name__ == "__main__":
    main()
