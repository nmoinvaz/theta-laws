"""Laws 1–4: Guo, Ye and Yin's theta values as Tunnell's counts times a product of lemniscatic sines.

For n odd, squarefree, with every prime ≡ 1 mod 4, b even with b² ≡ −1 mod n², π_n the primary divisor of b − i
of norm n and τ_n = (b + i)/(2n²), with θ(τ) = Σ (k/n) e^(2πik²τ) and P_n = ∏_{a ≤ (n−1)/2} sl(aϖ/π_n):

    (1) P_n² = π_n
    (2) Σ_k e^(2πik²τ_n) = π_n·θ₃(i)
    (3) θ(τ_n) = −(i/π_n)₄·(θ₃(i)/2)·(A − 2B)·P_n,  θ(τ_n + ½) = −(−2/π_n)₄·(θ₄(i)/2)·(C − 2D)·P_n
    (4) θ(τ_n)·n^(1/4)     = −β_n·(θ₃(i)/2)·(A − 2B)·G₄(π_n),
        θ(τ_n + ½)·n^(1/4) = −β_n·(2i/π_n)₄·(θ₄(i)/2)·(C − 2D)·G₄(π_n)

Controls: π̄_n for π_n in (1) and (2); in (3) the principal √π_n for P_n without the symbol; in (4) β_n without the
Legendre factors ∏ (q/q'), at composite n.

usage: uv run --with numpy --with mpmath python laws/lemniscatic.py [--max 3000] [--max-n 1300]
"""

import argparse
import cmath
import math

from square import TH3, TH4, VARPI, beta, cases, gauss4, product, quartic, theta, theta0, tunnell, unit


def check(n, b, pi_):
    pc = complex(*pi_)
    P = product(n, pi_)
    t, u = tunnell(n)
    t0, t1 = theta(n, b), theta(n, b + n * n)
    G, be = gauss4(n, pi_) / n ** 0.25, beta(n, pi_)
    r = dict(sq=abs(P * P / pc - 1) < 1e-9, sq_c=abs(P * P / pc.conjugate() - 1) < 1e-9,
             g0=abs(theta0(n, b) / (TH3 * pc) - 1) < 1e-9, g0_c=abs(theta0(n, b) / (TH3 * pc.conjugate()) - 1) < 1e-9,
             t=t, u=u)
    if t:
        r["odd"] = unit(t0 / (TH3 / 2 * P * t)) == (quartic(lambda i: i, pi_, n) + 2) % 4
        r["odd_c"] = unit(t0 / (TH3 / 2 * cmath.sqrt(pc) * t)) == 0
        r["g_odd"] = unit(t0 / (TH3 / 2 * t * G)) == (be + 2) % 4
        r["g_odd_c"] = unit(t0 / (TH3 / 2 * t * G)) == (beta(n, pi_, False) + 2) % 4
    else:
        r["zero"] = abs(t0) < 1e-9
    if u:
        r["even"] = unit(t1 / (TH4 / 2 * P * u)) == (quartic(lambda i: -2, pi_, n) + 2) % 4
        r["even_c"] = unit(t1 / (TH4 / 2 * P * u)) == 0
        r["g_even"] = unit(t1 / (TH4 / 2 * u * G)) == (be + quartic(lambda i: 2 * i, pi_, n) + 2) % 4
    return r


def tally(rows, key):
    got = [r[key] for r in rows if key in r]
    return f"{sum(got)} of {len(got)}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--max-n", type=int, default=1300)
    args = ap.parse_args()
    print(f"# θ₃(i)/2 − 2^(−3/4)·√(ϖ/π) = {TH3 / 2 - 2 ** -0.75 * math.sqrt(VARPI / math.pi):.1e}, "
          f"θ₄(i)/2 − √(ϖ/(4π)) = {TH4 / 2 - math.sqrt(VARPI / (4 * math.pi)):.1e}")
    for name, rows, top in (("primes", [check(*c) for c in cases(args.max, True)], args.max),
                            ("composite (n, b)", [check(*c) for c in cases(args.max_n, False)], args.max_n)):
        print(f"# {name} below {top:,}: {len(rows)}")
        print(f"(1) P_n² = π_n: {tally(rows, 'sq')}; with π̄_n (control): {tally(rows, 'sq_c')}")
        print(f"(2) Σ e^(2πik²τ_n) = π_n·θ₃(i): {tally(rows, 'g0')}; with π̄_n (control): {tally(rows, 'g0_c')}")
        print(f"(3) odd law where A ≠ 2B: {tally(rows, 'odd')}; θ(τ_n) = 0 where A = 2B: {tally(rows, 'zero')}; "
              f"principal √π_n, no symbol (control): {tally(rows, 'odd_c')}")
        print(f"(3) even law where C ≠ 2D: {tally(rows, 'even')}; without the symbol (control): "
              f"{tally(rows, 'even_c')}")
        ctrl = f"; without the Legendre factors (control): {tally(rows, 'g_odd_c')}" if "composite" in name else ""
        print(f"(4) odd Gauss-sum law: {tally(rows, 'g_odd')}{ctrl}; even Gauss-sum law: {tally(rows, 'g_even')}")


if __name__ == "__main__":
    main()
