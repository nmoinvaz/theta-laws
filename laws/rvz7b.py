"""Law 37: the twisted square roots over Q(√−7) for the twists by p and by 2p, from two parts of one theta sum.

ψ, θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4), z₇ = (1 + √−7)/2, G(χ), S(χ) and B(1, p) are as in (17), and Ω is RVZ's
Γ(1/7)Γ(2/7)Γ(4/7)/(4π²). For p ≡ 1 mod 4, each quartic character χ mod p and ζ₈ = e^(πi/4), let

    T₁ = Σ χ(n² + 7) θ½((n + √−7)/p),   T₄ = Σ χ(n² + 7) θ½(4(n + √−7)/p),   n ≡ 1 mod 8, n mod 8p,
    U = χ(2) ζ₈^(2 − (2/p)) S(χ) G(χ),   w = (√7 − 1)/(√7 + 2 (2/p)).

Then

    (37) T₁ + ζ₈ √p θ½(p√−7) = U · c · θ½(√−7) · B(1, p),   c = 1 at p ≡ 1 mod 8, 2 + √7 at p ≡ 5 mod 8
         T₁ − (1 + i) w T₄ + √p (ζ₈ θ½(p√−7) − (1 + i) w θ½(4p√−7)) = U · w · |θ½(z₇)| · B₂(p)

with B₂(p) an integer and L(E^(2p), 1) = (3 + (p/7)) (2π/√7) (Ω/√(2p)) B₂(p)² for E = 49a1, the curve of ψ.
|θ½(z₇)| = θ₃(√−7)/(2√2). From χ to χ̄, B(1, p) and B₂(p) change by the same sign: −1 if χ(7) = −1, else 1.

χ is (·/μ)₄ for each primary Gaussian prime μ of norm p, so χ(x) ≡ x^((p−1)/4) with i ≡ −μ₁/μ₂ mod μ.

The script computes B(1, p) by RVZ's formula and checks both lines at every prime p ≡ 1 mod 4 below --max, at both χ,
in floating point; L(E^(2p), 1) by PARI below --lmax; and both lines to 40 digits with mpmath at every p ≤ --digits.

Controls: without χ(2); ζ₈^(2 + (2/p)) for ζ₈^(2 − (2/p)); c of the other class; 2 for S(χ); w with −(2/p) for (2/p);
w = √3 − 1, the weight of (35); θ½(√−7) for |θ½(z₇)|; 2 for 3 + (p/7); without the √p terms, and without the θ½(4p√−7)
term, to 40 digits.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/rvz7b.py [--max 100000] [--lmax 3000]
       [--digits 113] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import mpmath as mp
import numpy as np

from common import isprime, legendre
from hexrv import primary

S7 = math.sqrt(7)
Z8 = np.exp(1j * np.pi / 4)                                             # ζ₈
SVAL = {1: 2, 1j: 1 - 1j, -1: 2j, -1j: 1 + 1j}
ODD = np.arange(1, 41, 2, dtype=float)
H7 = float(np.sum(np.exp(-np.pi * S7 * ODD ** 2 / 4)))                  # θ½(√−7)
HZ7 = complex(np.sum(np.exp(1j * np.pi * ODD ** 2 / 8 - np.pi * S7 * ODD ** 2 / 8)))   # θ½(z₇)
TH3 = sum(math.exp(-math.pi * S7 * k * k) for k in range(-20, 21))       # θ₃(√−7)
AZ7 = TH3 / (2 * math.sqrt(2))                                          # |θ½(z₇)|


def sums(p):
    """θ½((n + √−7)/p) and θ½(4(n + √−7)/p) at n ≡ 1 mod 8, n mod 8p; θ½((n + √−7)/(2p)) at n ≡ 1 mod 16, n mod 16p"""
    m = np.arange(1, int(8 * math.sqrt(p)) + 4, 2, dtype=np.int64)    # e^(−π√7 m²/(8p)) < 10⁻²⁰ past m = 8√p
    mf = m.astype(float) ** 2
    out = []
    for N, k, e in ((8 * p, 1, 4 * p), (8 * p, 4, p), (16 * p, 1, 8 * p)):
        A = np.zeros(N, dtype=complex)
        np.add.at(A, k * m * m % N, np.exp(-np.pi * S7 * mf / e))
        n = np.arange(1, N, N // p)
        out.append((n, (np.fft.ifft(A) * N)[n]))
    return out


def tally(p):
    c = Counter()
    cls = p % 8
    two = legendre(2, p)
    w = (S7 - 1) / (S7 + 2 * two)
    w_swap, w_hex = (S7 - 1) / (S7 - 2 * two), math.sqrt(3) - 1
    cc = 1 if cls == 1 else 2 + S7
    e8 = Z8 ** (2 - two)
    e8_swap = Z8 ** (2 + two)
    cc_swap = 2 + S7 if cls == 1 else 1
    (n, V1), (_, V4), (n16, VR) = sums(p)
    A = math.sqrt(p) * float(np.sum(np.exp(-np.pi * S7 * p * ODD ** 2 / 4)))
    A4 = math.sqrt(p) * float(np.sum(np.exp(-np.pi * S7 * p * ODD ** 2)))
    AR = math.sqrt(p) * complex(np.sum(np.exp(1j * np.pi * p * ODD ** 2 / 8 - np.pi * S7 * p * ODD ** 2 / 8)))
    vals = []
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p                                      # i mod μ
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = np.array([0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)])
        G = np.sum(chi[1:] * np.exp(2j * np.pi * np.arange(1, p) / p))
        chi7, chi2 = complex(chi[7 % p]), complex(chi[2])
        S = SVAL[chi7]
        b1x = (np.sum(chi[(n16 * n16 + 7) % p] * VR) + AR) / (S * G * HZ7)   # RVZ's formula for B(1, p)
        b1 = round(b1x.real)
        T1 = np.sum(chi[(n * n + 7) % p] * V1)
        T4 = np.sum(chi[(n * n + 7) % p] * V4)
        U = chi2 * e8 * S * G

        def near(x):
            return abs(x - round(x.real)) < 1e-6

        def fits(x, y, t=b1):
            return abs(x - y) < 1e-8 * abs(G) * max(abs(t), 1)

        lhs1 = T1 + Z8 * A
        rhs1 = U * cc * H7 * b1
        c[cls] += 1
        c[cls, "b1int"] += near(b1x)
        c[cls, "b1zero"] += b1 == 0
        c[cls, "a"] += fits(lhs1, rhs1)
        c[cls, "a_chi2"] += fits(lhs1, rhs1 / chi2)
        c[cls, "a_z8"] += fits(lhs1, rhs1 / e8 * e8_swap)
        c[cls, "a_c"] += fits(lhs1, rhs1 / cc * cc_swap)
        c[cls, "a_S"] += fits(lhs1, rhs1 / S * 2)

        def b2(ww, unit=U, az=AZ7):
            return (T1 - (1 + 1j) * ww * T4 + Z8 * A - (1 + 1j) * ww * A4) / (unit * ww * az)

        x = b2(w)
        k = round(x.real)
        c[cls, "b"] += near(x)
        c[cls, "bzero"] += k == 0
        c[cls, "b_swap"] += near(b2(w_swap))
        c[cls, "b_hex"] += near(b2(w_hex))
        c[cls, "b_z8"] += near(b2(w, U / e8 * e8_swap))
        c[cls, "b_S"] += near(b2(w, U / S * 2))
        c[cls, "b_h7"] += near(b2(w, U, H7))
        vals.append((chi7, b1, k))
    (c7, b1a, ka), (_, b1b, kb) = vals
    eta = -1 if c7 == -1 else 1
    c[cls, "eta"] += b1b == eta * b1a and kb == eta * ka
    return c, (p, ka)


def exact(p):
    """the larger residual of the two lines of (37) to 40 digits at each χ, the same without the √p terms, and the
    second line without its θ½(4p√−7) term"""
    mp.mp.dps = 40
    s7 = mp.sqrt(7)
    ii = mp.mpc(0, 1)
    z8 = mp.exp(ii * mp.pi / 4)

    def h(z, top):
        return mp.fsum(mp.exp(ii * mp.pi * m * m * z / 4) for m in range(1, top, 2))

    two = legendre(2, p)
    w = (s7 - 1) / (s7 + 2 * two)
    cc = 1 if p % 8 == 1 else 2 + s7
    h7, hz = h(ii * s7, 41), h((1 + ii * s7) / 2, 41)
    az = mp.jtheta(3, 0, mp.exp(-mp.pi * s7)) / (2 * mp.sqrt(2))
    A, A4 = mp.sqrt(p) * h(ii * p * s7, 41), mp.sqrt(p) * h(4 * ii * p * s7, 41)
    AR = mp.sqrt(p) * h(p * (1 + ii * s7) / 2, 41)
    top = int(12 * math.sqrt(p)) + 5                                    # e^(−π√7 m²/(8p)) < 10⁻⁴² past m = 12√p
    out = []
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = [0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)]
        G = mp.fsum(chi[x] * mp.exp(2j * mp.pi * x / p) for x in range(1, p))
        S = SVAL[complex(chi[7 % p])]
        b1 = (mp.fsum(chi[(n * n + 7) % p] * h((n + ii * s7) / (2 * p), top) for n in range(1, 16 * p, 16)) + AR) \
            / (S * G * hz)
        b1 = int(mp.nint(b1.real))
        T1 = mp.fsum(chi[(n * n + 7) % p] * h((n + ii * s7) / p, top) for n in range(1, 8 * p, 8))
        T4 = mp.fsum(chi[(n * n + 7) % p] * h(4 * (n + ii * s7) / p, top) for n in range(1, 8 * p, 8))
        U = chi[2] * z8 ** (2 - two) * S * G
        k = int(mp.nint(((T1 - (1 + ii) * w * T4 + z8 * A - (1 + ii) * w * A4) / (U * w * az)).real))
        r1 = T1 - U * cc * h7 * b1
        r2 = T1 - (1 + ii) * w * T4 - U * w * az * k
        out.append((max(abs(r1 + z8 * A), abs(r2 + z8 * A - (1 + ii) * w * A4)), max(abs(r1), abs(r2)),
                    abs(r2 + z8 * A)))
    return out


def lvalues(b2, top):
    """L(E^(2p), 1) by PARI against (3 + (p/7))(2π/√7)(Ω/√(2p)) B₂(p)², and with 2 for 3 + (p/7)"""
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(30)
    mp.mp.dps = 30
    e = pari.ellinit([1, -1, 0, -2, -1])                               # 49a1, L(e, s) = L(ψ, s)
    om = mp.gamma(mp.mpf(1) / 7) * mp.gamma(mp.mpf(2) / 7) * mp.gamma(mp.mpf(4) / 7) / (4 * mp.pi ** 2)
    n = nz = ok = kz = zeros = ctl = 0
    worst = mp.mpf(0)
    for p, k in b2:
        if p >= top:
            continue
        lv = mp.mpf(str(pari.lfun(pari.ellminimalmodel(pari.ellinit(pari.elltwist(e, 8 * p))), 1)))
        base = 2 * mp.pi / mp.sqrt(7) * om / mp.sqrt(2 * p) * k * k
        n += 1
        if k:
            nz += 1
            err = abs(lv / ((3 + legendre(p, 7)) * base) - 1)
            worst = max(worst, err)
            ok += err < 1e-20
            ctl += abs(lv / (2 * base) - 1) < 1e-20
        else:
            kz += 1
            zeros += abs(lv) < 1e-20
    return n, nz, ok, kz, zeros, worst, ctl


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100000)
    ap.add_argument("--lmax", type=int, default=3000)
    ap.add_argument("--digits", type=int, default=113)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(5, args.max, 4) if isprime(p)]
    with multiprocessing.Pool(args.jobs) as pool:
        res = pool.map(tally, ps, chunksize=4)
        small = [p for p in ps if p <= args.digits]
        rows = [x for out in pool.map(exact, small, chunksize=1) for x in out]
    c = sum((r[0] for r in res), Counter())
    b2 = [r[1] for r in res]
    print(f"# primes p ≡ 1 mod 4 below {args.max:,}, both χ; U = χ(2)·ζ₈^(2−(2/p))·S(χ)·G(χ), "
          f"w = (√7 − 1)/(√7 + 2(2/p))")
    for k in (1, 5):
        print(f"p ≡ {k} mod 8: {c[k]} (p, χ); RVZ's B(1, p) an integer at {c[k, 'b1int']}, zero at {c[k, 'b1zero']}")
        print(f"  (37) T₁ + ζ₈·√p·θ½(p√−7) = U·c·θ½(√−7)·B(1, p): {c[k, 'a']}; without χ(2) (control) at "
              f"{c[k, 'a_chi2']}; ζ₈^(2+(2/p)) for ζ₈^(2−(2/p)) (control) at {c[k, 'a_z8']}; c of the other class "
              f"(control) at {c[k, 'a_c']}; 2 for S(χ) (control) at {c[k, 'a_S']}")
        print(f"  (37) B₂(p) an integer: {c[k, 'b']}, zero at {c[k, 'bzero']}; w with −(2/p) (control) at "
              f"{c[k, 'b_swap']}; w = √3 − 1 (control) at {c[k, 'b_hex']}; ζ₈^(2+(2/p)) for ζ₈^(2−(2/p)) (control) "
              f"at {c[k, 'b_z8']}; 2 for S(χ) (control) at {c[k, 'b_S']}; θ½(√−7) for |θ½(z₇)| (control) at "
              f"{c[k, 'b_h7']}")
        print(f"  B(1, p) and B₂(p) change by −1 from χ to χ̄ exactly where χ(7) = −1: at {c[k, 'eta']} of "
              f"{c[k] // 2} p")
    n, nz, ok, kz, zeros, worst, ctl = lvalues(b2, args.lmax)
    print(f"L(E^(2p), 1) = (3 + (p/7))·(2π/√7)·(Ω/√(2p))·B₂(p)² by PARI at the {n} primes p ≡ 1 mod 4 below "
          f"{args.lmax:,}: {ok} of the {nz} with B₂ ≠ 0 within 10⁻²⁰ (worst relative error {mp.nstr(worst, 3)}); "
          f"L = 0 at {zeros} of the {kz} with B₂ = 0; 2 for 3 + (p/7) (control) at {ctl}")
    print(f"to 40 digits at the {len(small)} primes p ≡ 1 mod 4 up to {args.digits}, both χ: residual at most "
          f"{mp.nstr(max(r[0] for r in rows), 3)} at {len(rows)} (p, χ); without the √p terms (control) off by more "
          f"than 10⁻³⁵ at {sum(r[1] > 1e-35 for r in rows)}; the second line without its θ½(4p√−7) term (control) at "
          f"{sum(r[2] > 1e-35 for r in rows)}")


if __name__ == "__main__":
    main()
