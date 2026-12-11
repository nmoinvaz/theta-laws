"""Laws 7–10: the hexagonal twin. Products of f = −2℘/℘′ on Z + Zω, and theta values at discriminant −12 that are
square roots of L(1) for y² = x³ + p³ and y² = x³ − 8p³.

    (7)  Q_n = ∏_{k=1}^{(n−1)/2} κ'·f(k/π_n),  Q_n² = (−√−3/π_n)₂·π_n
         at n = pq: Q_n = (π̄_p/π_q)₂ (π̄_q/π_p)₂ · V · Q_p Q_q, with V the same product over k prime to n, V = ±1
    (8)  θ₀(τ) = q*·θ₄(√−3),  θ₀(τ + ½) = (−2/p)·q*·θ₃(√−3), with Shimura multipliers q* and (−2/p)·q*
    (9)  L(E^(p), 1) = π·|θ(τ)|²/(√(9 + 6√3)·p),  θ(τ)² = (−12/p)₄·12·c₂·Ш·θ₄(√−3)·θ₀(τ),
         θ(τ) = 2√3·θ₄(√−3)·(2/𝔓)₁₂·M_p·Q_q,  M_p² = c₂·Ш
    (10) L(E^(−2p), 1) = π·|θ(τ + ½)|²/(12^(1/4)·p),  θ(τ + ½)² = (−12/p)₄·4·Ш·θ₃(√−3)·θ₀(τ + ½),
         θ(τ + ½) = 2·θ₃(√−3)·(2/q)₃·M'_p·Q_q,  M'_p² = Ш

The phases of the second lines of (9) and (10) follow from an Atkin–Lehner matrix: for w = (B + √−3)/(2p²), with
B = b for τ and b + p² for τ + ½, and m = (B² + 3)/p², take x, z with p²x² + 4Bxz + 4mz² = 1. Then
M = (p²x, −mz − Bx; 4p²z, p²x) maps w to −w̄, (2z/p) = (−12/p)₄, and θ(w)/θ̄(w) = (−12/p)₄ q*/√p, times (−2/p) at
τ + ½. The script finds M by search and checks the last two. With (7), the phases of the third lines follow from
those of the second, as (2/q)₃ = q/q* and (2/𝔓)₁₂²·(−√−3/q)₂·q/q* = (−12/p)₄; the script checks both.

Here p ≡ 1 mod 12 is prime, b odd with b² ≡ −3 mod 4p², τ = (b + √−3)/(2p²), q ≡ 1 mod 3 the prime of norm p with
q² | (b − √−3)/2, q* its associate ≡ 1 mod 2√−3, θ₀ = Σ e^(2πik²τ), θ = Σ (k/p) e^(2πik²τ), E^(p): y² = x³ + p³,
c₂ its Tamagawa number at 2, Ш the analytic order of the Tate–Shafarevich group, (−12/p)₄ = (−12)^((p−1)/4) mod p,
(2/𝔓)₁₂ ≡ 2^((p−1)/12) at the prime 𝔓 of Z[ζ₁₂] over q with ζ₁₂ ≡ −βω, β ≡ ((p − 1)/2)!. In (7) n is a product
of primes ≡ 1 mod 3 and π_n ≡ 1 mod 3 the product of primes of Z[ω] above them, π_p = −(a + bω) with a ≡ 2, b ≡ 0 mod 3.

Controls: (7) Q_n² = π_n, and Q_n = V·Q_p Q_q at n = pq; (8) q̄* for q*; (9) and (10) without (−12/p)₄, and (9)
without (2/𝔓)₁₂; the phases without (−12/p)₄; q*/q for q/q*.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/hexagonal.py [--max 3000] [--max7 6000]
"""

import argparse
import cmath
import itertools
import math

import cypari2

import numpy as np

from common import isprime, jacobi, prod
from hexagon import (KAP, S3, T3, T4, W, coords, f, half_product, multiplier, multiplier_half, omega_mod,
                     prime_over, primary, star, theta)


def twist(pari, e0, n):
    """L(1), the Tamagawa number at 2 and the analytic order of Ш for the twist of y² = x³ + 1 by n"""
    e = pari.ellminimalmodel(pari.ellinit(pari.elltwist(e0, pari.quaddisc(n))))
    lv = float(pari.lfun(e, 1))
    c2 = int(pari.elllocalred(e, 2)[3])
    if abs(lv) < 1e-10:
        return lv, c2, 0
    om = float(pari.real(e.omega()[0])) * (2 if float(e.disc()) > 0 else 1)
    return lv, c2, round(lv / om * int(pari.elltors(e)[0]) ** 2 / int(pari.ellglobalred(e)[2]))


def law7(top):
    """(7) at primes p ≡ 1 mod 3 below top and at products of two or three of those below 200"""
    out = dict(p=0, ok=0, ctl=0, n=0, nok=0, nctl=0, pairs=0, split=0, split_ctl=0, vplus=0)
    rows = []
    for p in (p for p in range(7, top, 6) if isprime(p)):
        a, b = primary(p)
        pi_ = -(a + b * W)
        w = (-a * pow(b, -1, p)) % p
        sym = 1 if pow((-1 - 2 * w) % p, (p - 1) // 2, p) == 1 else -1
        Q = half_product(p, pi_)
        out["p"] += 1
        out["ok"] += abs(Q * Q - sym * pi_) < 1e-8 * p
        out["ctl"] += abs(Q * Q - pi_) < 1e-8 * p
        if p < 200:
            rows.append((p, pi_, sym))
    for k in (2, 3):
        for grp in itertools.combinations(rows, k):
            n = math.prod(r[0] for r in grp)
            if n > 40000:
                continue
            pin, sym = math.prod(r[1] for r in grp), math.prod(r[2] for r in grp)
            Q = half_product(n, pin)
            out["n"] += 1
            out["nok"] += abs(Q * Q - sym * pin) < 1e-6 * n
            out["nctl"] += abs(Q * Q - pin) < 1e-6 * n
            if k == 2:
                (p, pp, _), (q, pq, _) = grp
                ks = np.array([j for j in range(1, (n - 1) // 2 + 1) if math.gcd(j, n) == 1])
                V = prod(KAP * f(ks / pin))
                sg = sym2(pp.conjugate(), q, pq) * sym2(pq.conjugate(), p, pp)
                QQ = half_product(p, pp) * half_product(q, pq)
                unit = abs(V - round(V.real)) < 1e-6 and abs(round(V.real)) == 1
                out["pairs"] += 1
                out["split"] += unit and abs(Q - sg * V * QQ) < 1e-6 * abs(Q)
                out["split_ctl"] += abs(Q - V * QQ) < 1e-6 * abs(Q)
                out["vplus"] += unit and round(V.real) == 1
    return out


def sym2(z, q, piq):
    """(z/π_q)₂ for z in Z[ω] and π_q of norm q"""
    x, y = coords(z)
    return jacobi((x + y * omega_mod(piq, q)) % q, q)


def atkin_lehner(p, B):
    """(x, z, m) with p²x² + 4Bxz + 4mz² = 1, m = (B² + 3)/p²"""
    m = (B * B + 3) // (p * p)
    for z in range(-p, p + 1):
        disc = 16 * B * B * z * z - 4 * p * p * (4 * m * z * z - 1)
        r = math.isqrt(max(disc, 0))
        if disc >= 0 and r * r == disc:
            for sg in (1, -1):
                if (-4 * B * z + sg * r) % (2 * p * p) == 0:
                    return (-4 * B * z + sg * r) // (2 * p * p), z, m
    return None


def phase(p, b, half, t, qs, q4, c):
    """the phase of θ(w) by the Atkin–Lehner matrix, w = τ or τ + ½"""
    B = b + p * p if half else b
    sol = atkin_lehner(p, B)
    if sol is None:
        return
    x, z, m = sol
    assert (p * p * x) ** 2 + (m * z + x * B) * 4 * p * p * z == p * p     # det M = p²
    c["am"] += 1
    c["asym"] += jacobi(2 * z % p, p) == q4
    if abs(t) > 1e-9:
        r = t / t.conjugate() * math.sqrt(p) / qs * (jacobi(-2, p) if half else 1)
        k = "a10" if half else "a9"
        c[k + "n"] += 1
        c[k] += abs(r - q4) < 1e-8
        c[k + "c"] += abs(r - 1) < 1e-8


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--max7", type=int, default=6000)
    args = ap.parse_args()
    s7 = law7(args.max7)
    print(f"(7) Q_p² = (−√−3/π_p)₂·π_p at {s7['ok']} of {s7['p']} primes p ≡ 1 mod 3 below {args.max7:,}, Q_p² = π_p "
          f"(control) at {s7['ctl']}; at {s7['nok']} of {s7['n']} products of two or three primes below 200, "
          f"Q_n² = π_n (control) at {s7['nctl']}")
    print(f"(7) at the {s7['pairs']} n = pq: V = ±1 and Q_n = (π̄_p/π_q)₂ (π̄_q/π_p)₂ V Q_p Q_q at {s7['split']}, "
          f"Q_n = V Q_p Q_q (control) at {s7['split_ctl']}; V = +1 at {s7['vplus']}")
    pari = cypari2.Pari(sizemax=2 * 10 ** 9)
    pari.default("debugmem", 0)
    pari.set_real_precision(38)
    e0 = pari.ellinit([0, 0, 0, 0, 1])
    c = dict(rows=0, g0=0, g0c=0, gh=0, mu=0, muh=0, L=0, Lh=0, nz=0, sq=0, sqc=0, rt=0, rtc=0, nzh=0, sqh=0,
             sqhc=0, rth=0, c3=0, c3c=0, z12=0, z12c=0, am=0, asym=0, a9=0, a9c=0, a9n=0, a10=0, a10c=0, a10n=0)
    for p in (p for p in range(13, args.max, 12) if isprime(p)):
        lv, c2, sha = twist(pari, e0, p)
        lh, _, shah = twist(pari, e0, -2 * p)
        q4 = 1 if pow(-12 % p, (p - 1) // 4, p) == 1 else -1
        beta = math.factorial((p - 1) // 2) % p
        for b in (b for b in range(1, 2 * p * p, 2) if (b * b + 3) % (4 * p * p) == 0):
            q = prime_over(p, b)
            qs = star(q)
            w = omega_mod(q, p)
            Q = half_product(p, q)
            t, t0 = theta(p, b), theta(p, b, chi=False)
            th, th0 = theta(p, b, half=True), theta(p, b, chi=False, half=True)
            c["rows"] += 1
            u = q / qs
            c3 = W ** [1, w, w * w % p].index(pow(2, (p - 1) // 3, p))
            z12 = [pow(-beta * w % p, j, p) for j in range(12)]
            s2 = 1 if pow(-(2 * w + 1) % p, (p - 1) // 2, p) == 1 else -1
            e6 = cmath.exp(1j * math.pi * z12.index(pow(2, (p - 1) // 12, p)) / 3) * s2
            c["c3"] += abs(c3 - u) < 1e-9
            c["c3c"] += abs(c3 - 1 / u) < 1e-9
            c["z12"] += abs(e6 * u - q4) < 1e-9
            c["z12c"] += abs(e6 / u - q4) < 1e-9
            phase(p, b, False, t, qs, q4, c)
            phase(p, b, True, th, qs, q4, c)
            c["g0"] += abs(t0 - qs * T4) < 1e-9 * abs(qs)
            c["g0c"] += abs(t0 - qs.conjugate() * T4) < 1e-9 * abs(qs)
            c["gh"] += abs(th0 - jacobi(-2, p) * qs * T3) < 1e-9 * abs(qs)
            c["mu"] += abs(multiplier(qs) - qs) < 1e-9 * abs(qs)
            c["muh"] += abs(multiplier_half(qs) - jacobi(-2, p) * qs) < 1e-9 * abs(qs)
            c["L"] += abs(math.pi * abs(t) ** 2 / (math.sqrt(9 + 6 * S3) * p) - lv) < 1e-9 * max(1, lv)
            c["Lh"] += abs(math.pi * abs(th) ** 2 / (12 ** 0.25 * p) - lh) < 1e-9 * max(1, lh)
            if sha:
                c["nz"] += 1
                c["sq"] += abs(t * t / (12 * c2 * sha * T4 * t0) - q4) < 1e-8
                c["sqc"] += abs(t * t / (12 * c2 * sha * T4 * t0) - 1) < 1e-8
                k2 = z12.index(pow(2, (p - 1) // 12, p))
                m = t / (2 * S3 * T4 * Q * cmath.exp(1j * math.pi * k2 / 6))
                r = t / (2 * S3 * T4 * Q)
                c["rt"] += abs(m.imag) < 1e-8 * abs(m) and abs(m.real ** 2 - c2 * sha) < 1e-6
                c["rtc"] += abs(r.imag) < 1e-8 * abs(r)
            if shah:
                c["nzh"] += 1
                c["sqh"] += abs(th * th / (4 * shah * T3 * th0) - q4) < 1e-8
                c["sqhc"] += abs(th * th / (4 * shah * T3 * th0) - 1) < 1e-8
                v = th / (2 * T3 * c3 * Q)
                c["rth"] += abs(v.imag) < 1e-8 and abs(v.real - round(v.real)) < 1e-6 and round(v.real) ** 2 == shah
    box = [s + t * W for s in range(-61, 62, 2) for t in range(-60, 61, 2) if (s + t) % 3 == 1 and math.gcd(s, t) == 1]
    mb = sum(abs(multiplier(z) - z) < 1e-9 * abs(z) for z in box)
    mbh = sum(abs(multiplier_half(z) - jacobi(-2, round(abs(z) ** 2)) * z) < 1e-9 * abs(z) for z in box)
    print(f"# pairs (p, b) for primes p ≡ 1 mod 12 below {args.max:,}: {c['rows']}")
    print(f"(8) θ₀(τ) = q*·θ₄(√−3) at {c['g0']}, with q̄* (control) at {c['g0c']}; θ₀(τ + ½) = (−2/p)·q*·θ₃(√−3) at "
          f"{c['gh']}; multiplier q* at {c['mu']} and (−2/p)·q* at {c['muh']}, and at {mb} and {mbh} of the {len(box)} "
          f"q* = s + tω ≡ 1 mod 2√−3 with |s|, |t| ≤ 61")
    print(f"(9) L(E^(p), 1) at {c['L']}; θ(τ)² at {c['sq']} of the {c['nz']} with Ш ≠ 0, without (−12/p)₄ (control) "
          f"at {c['sqc']}; θ(τ)/(2√3·θ₄(√−3)·(2/𝔓)₁₂·Q_q) real with square c₂·Ш at {c['rt']}, θ/(2√3·θ₄·Q_q) real "
          f"(control) at {c['rtc']}")
    print(f"(10) L(E^(−2p), 1) at {c['Lh']}; θ(τ + ½)² at {c['sqh']} of the {c['nzh']} with Ш ≠ 0, without (−12/p)₄ "
          f"(control) at {c['sqhc']}; θ(τ + ½)/(2·θ₃(√−3)·(2/q)₃·Q_q) an integer with square Ш at {c['rth']}")
    print(f"(9), (10) phases: M found at {c['am']} of {2 * c['rows']} (p, b, w), (2z/p) = (−12/p)₄ at {c['asym']}; "
          f"θ(τ)/θ̄(τ) = (−12/p)₄ q*/√p at {c['a9']} of {c['a9n']} with θ ≠ 0, without (−12/p)₄ (control) at "
          f"{c['a9c']}; θ(τ + ½)/θ̄(τ + ½) = (−12/p)₄ (−2/p) q*/√p at {c['a10']} of {c['a10n']}, without (control) at "
          f"{c['a10c']}; (2/q)₃ = q/q* at {c['c3']}, q*/q (control) at {c['c3c']}; "
          f"(2/𝔓)₁₂²·(−√−3/q)₂·q/q* = (−12/p)₄ at {c['z12']}, with q*/q (control) at {c['z12c']}")
    om = float(pari.real(e0.omega()[0]))
    print(f"# 6·θ₄(√−3)²/Ω − √(9 + 6√3)/π = {6 * T4 ** 2 / om - math.sqrt(9 + 6 * S3) / math.pi:.1e}, Ω the real "
          f"period of y² = x³ + 1")


if __name__ == "__main__":
    main()
