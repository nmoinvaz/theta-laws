"""The steps of the proof of (3) up to sign, odd and even, at every n.

Even phase. Let b' = b + n², m' = (b'² + 1)/n², w = τ_n + ½ = (b' + i)/(2n²) and χ = (·/n). For e, f with
n²e² + 4b'ef + 4m'f² = 1, the matrix M = (n²e, −m'f − b'e; 4n²f, n²e) has det n² and maps w to −w̄. Then:

    (a) θ(Mτ)/θ₀(Mτ) = χ(2f) n^(−1/2) θ(τ)/θ₀(n²τ)          for all τ, by Poisson summation
    (b) 4n²f·w + n²e = ±π̄_n²  and  (f/n) = (2/n)
    (c) θ₀(τ_n + ½) = (2/n) π_n θ₄(i)
    (d) θ(w)/θ̄(w) = (2/n) π_n/√n

(a) at τ = w with (c) gives (d). M is found from n² − 4f² = g², e = (−2b'f ± g)/n², independently of (b).

Modulus, with PARI: L(E_n, 1) = π|θ(τ_n)|²/(4√2 n) and L(E_2n, 1) = π|θ(τ_n + ½)|²/(2√2 n) (Guo–Ye–Yin), and
|θ(τ_n)| = θ₃(i)/2 |A − 2B| n^(1/4), |θ(τ_n + ½)| = θ₄(i)/2 |C − 2D| n^(1/4) (Tunnell).

Controls: χ(f) for χ(2f) in (a); no (2/n) in (c) and (d). Both differ from the law only at n ≡ 5 mod 8.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/phase.py [--max 400] [--lmax 1300]
"""

import argparse
import cmath
import math
from fractions import Fraction

import cypari2
import mpmath as mp

from common import jacobi
from square import cases, theta, tunnell

TH3 = float(mp.jtheta(3, 0, mp.exp(-mp.pi)))
TH4 = float(mp.jtheta(4, 0, mp.exp(-mp.pi)))


def th(n, re, im):
    """Σ (k/n) e^(2πik²τ) at τ = re + i·im, re a Fraction, phases reduced exactly; n = 1 gives θ₀"""
    K = int(math.sqrt(36 / (2 * math.pi * im))) + 3
    tot = 0j
    for k in range(-K, K + 1):
        c = jacobi(k % n, n) if n > 1 else 1
        if c:
            f = (k * k * re.numerator) % re.denominator / re.denominator
            tot += c * cmath.exp(2j * math.pi * f) * math.exp(-2 * math.pi * k * k * im)
    return tot


def close(a, b):
    return abs(a - b) < 1e-8 * max(1, abs(b))


def atkin_lehner(n, b1, m1):
    """(e, f) with n²e² + 4b'ef + 4m'f² = 1"""
    for f in range(-(n // 2), n // 2 + 1):
        g = math.isqrt(n * n - 4 * f * f)
        if g * g == n * n - 4 * f * f:
            for sg in (1, -1):
                if (-2 * b1 * f + sg * g) % (n * n) == 0:
                    e = (-2 * b1 * f + sg * g) // (n * n)
                    if n * n * e * e + 4 * b1 * e * f + 4 * m1 * f * f == 1:
                        return e, f
    raise ValueError((n, b1))


def steps(top):
    ok = dict.fromkeys(["a", "a_ctl", "b", "c", "c_ctl", "d", "d_ctl", "zero"], 0)
    pairs = [c for primes in (True, False) for c in cases(top, primes)]
    for n, b, pi_ in pairs:
        b1 = b + n * n
        m1 = (b1 * b1 + 1) // (n * n)
        e, f = atkin_lehner(n, b1, m1)
        A, B, C, D = n * n * e, -m1 * f - b1 * e, 4 * n * n * f, n * n * e
        two = jacobi(2, n)
        pc = complex(*pi_).conjugate() ** 2
        cwd = complex(n * n * e + 2 * f * b1, 2 * f)
        ok["b"] += (close(cwd, pc) or close(cwd, -pc)) and jacobi(f % n, n) == two
        p, q = Fraction(100 * b1 + 37, 200 * n * n), Fraction(13, 20 * n * n)
        den = (C * p + D) ** 2 + (C * q) ** 2
        re, im = ((A * p + B) * (C * p + D) + A * C * q * q) / den, float(q * (A * D - B * C) / den)
        lhs = th(n, re, im) / th(1, re, im)
        rhs = th(n, p, float(q)) / th(1, n * n * p, float(n * n * q)) / math.sqrt(n)
        ok["a"] += close(lhs, jacobi(2 * f % n, n) * rhs)
        ok["a_ctl"] += close(lhs, jacobi(f % n, n) * rhs)
        v = th(1, Fraction(b1, 2 * n * n), 1 / (2 * n * n)) / (complex(*pi_) * TH4)
        ok["c"] += close(v, two)
        ok["c_ctl"] += close(v, 1)
        t = th(n, Fraction(b1, 2 * n * n), 1 / (2 * n * n))
        if abs(t) < 1e-9:
            ok["zero"] += 1
            continue
        r = t / t.conjugate() * math.sqrt(n) / complex(*pi_)
        ok["d"] += close(r, two)
        ok["d_ctl"] += close(r, 1)
    return len(pairs), len({c[0] for c in pairs}), ok


def moduli(pari, top, primes):
    worst, count, zero = 0.0, 0, 0
    for n, b, _ in {c[0]: c for c in cases(top, primes)}.values():
        u = tunnell(n)
        for k, (t, scale, const, twist) in enumerate(((theta(n, b), 4, TH3, 1), (theta(n, b + n * n), 2, TH4, 4))):
            lv = float(pari.lfun(pari.ellinit([0, 0, 0, -twist * n * n, 0]), 1))
            gyy = math.pi * abs(t) ** 2 / (scale * math.sqrt(2) * n)
            tun = const / 2 * abs(u[k]) * n ** 0.25
            if u[k]:
                worst = max(worst, abs(lv - gyy) / lv, abs(abs(t) - tun) / tun)
            else:
                zero += 1
                worst = max(worst, abs(lv), abs(t))
        count += 1
    return count, zero, worst


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=400)
    ap.add_argument("--lmax", type=int, default=1300)
    args = ap.parse_args()
    total, ns, ok = steps(args.max)
    print(f"even phase, all (n, b) with n < {args.max}: {total} pairs at {ns} values of n")
    print(f"  (a) Poisson identity at τ = (b' + 0.37 + 1.3i)/(2n²): {ok['a']} of {total}; "
          f"χ(f) for χ(2f) (control): {ok['a_ctl']}")
    print(f"  (b) 4n²f·w + n²e = ±π̄² and (f/n) = (2/n): {ok['b']} of {total}")
    print(f"  (c) θ₀(τ_n + ½) = (2/n) π_n θ₄(i): {ok['c']} of {total}; no (2/n) (control): {ok['c_ctl']}")
    nz = total - ok["zero"]
    print(f"  (d) θ(w)/θ̄(w) = (2/n) π_n/√n: {ok['d']} of {nz} with θ ≠ 0; no (2/n) (control): {ok['d_ctl']}")
    print("  the controls differ from the law only at n ≡ 5 mod 8")
    pari = cypari2.Pari()
    pari.set_real_precision(30)
    for primes, top in ((True, 200), (False, args.lmax)):
        count, zero, worst = moduli(pari, top, primes)
        print(f"moduli, L(E_n, 1) and L(E_2n, 1) by PARI against Guo–Ye–Yin and Tunnell, {count} "
              f"{'primes below 200' if primes else f'composite n below {args.lmax}'}: worst relative error "
              f"{worst:.1e}; {zero} zero L-values")


if __name__ == "__main__":
    main()
