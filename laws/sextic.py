"""Laws 22 and 23: the sextic twists y² = x³ ∓ 432p and y² = x³ ∓ 432p⁵ through law (20), and their Taylor laws mod p.

For p ≡ 1 mod 18 prime, π₁ = −(a + bω) the primary prime of norm p, w₁ ≡ ω mod π₁ and φ = (·/π₁)₆ the sextic
residue symbol, φ(k) = e^(πij/3) when k^((p−1)/6) ≡ (−w₁²)^j mod p. θ_r are Rosu's thetas of cubic.py and ϑ_r the odd
thetas of fermat.py, at the CM point of law (20); R_φ = Σ_k φ(k)·θ_r(k)/θ_0 and V_φ = Σ_k φ(k)·ϑ_r(k)/θ_0, r(k) ≡ k:

    (22) p ≡ 1 mod 36, φ even:
         S = |R_φ|²/(9·p^(1/6)) and S' = |R_φ̄|²/(9·p^(5/6)) are squares
         R_φ⁶ = ε·3⁶·S³·π̄₁,  R_φ̄⁶ = ε·3⁶·S'³·π̄₁⁵,  ε ≡ (−3)^((p−1)/4) mod p
         T = R_φ·R_φ̄/(9·π̄₁) is an integer, T² = S·S',  9T ≡ B_((p−1)/36)·B_(5(p−1)/36)   (mod p)
         S  ≡ (−3)^((p−25)/12)·(((p−1)/3)!/((p−1)/6)!)⁴·B_((p−1)/36)²
         S' ≡ (−3)^((5p−29)/12)·(((p−1)/6)!/((p−1)/3)!)⁴·B_(5(p−1)/36)²   (mod p)
    (23) p ≡ 19 mod 36, φ odd, b′ ≡ 9 mod 36; σ = ±1 with −σ·π₁ ≡ ω^k or ω^k (1 + 2ω) mod 4 (−ε of law 21):
         S = |V_φ|²/(4·p^(1/6)) and S' = |V_φ̄|²/(4·p^(5/6)) are squares
         V_φ⁶ = σ·4³·S³·π̄₁ and V_φ̄⁶ = σ·4³·S'³·π̄₁⁵
         T = V_φ·V_φ̄/(4·π̄₁) is an integer, T² = S·S',  T ≡ σ·(−3)^((p−7)/4)·c_((p−7)/12)·c_((5p−11)/12)   (mod p)
         S  ≡ (−3)^((p−19)/12)·(((p−1)/3)!/((p−1)/6)!)⁴·c_((p−7)/12)²
         S' ≡ (−3)^((5p−23)/12)·(((p−1)/6)!/((p−1)/3)!)⁴·c_((5p−11)/12)²   (mod p)

B_k is RVZ's a_3k(0) (OEIS A206309) and c_n their c_n(0), with c_0 = t, c_1 = 1 + t³ and
c_(n+1) = (1 − 8t³)·c_n′ + (16n + 9)·t²·c_n − 4n(2n + 1)·t·c_(n−1) (Rodriguez Villegas and Zagier 1995, Theorem 3).
Below --lmax, PARI checks that S and S' are the analytic orders of Ш, L(E, 1)/ellbsd(E): of y² = x³ − 432p⁵ and
y² = x³ − 432p in (22), of y² = x³ + 432p⁵ and y² = x³ + 432p in (23).

Moving b′ by 6p² multiplies each θ_r by e^(−πi/12) and each ϑ_r by e^(−9πi/4). R_φ does not change, but V_φ
turns by e^(−πi/6): the sign of V_φ⁶ flips and T turns by e^(−πi/3). b′ ≡ 9 mod 36 fixes both.

Controls: S against the other curve's Ш; π₁ for π̄₁ in the sixth powers and in T; −B·B for B·B; the factorial ratio
inverted in the congruences for S and S'; in (23), −σ for σ, and b′ moved by 6p².

usage: uv run --with numpy --with mpmath --with cypari2 python laws/sextic.py [--max 6000] [--lmax 2000]
"""

import argparse
import math

import cypari2
import numpy as np

from common import isprime, sym_int
from cubic import rvz_b, theta_r
from fermat import odd_theta, point
from hexagon import W, primary, sign4

Z6 = -W * W                                                     # e^(πi/3)


def rvz_c(n, p):
    """c_n(0) mod p by RVZ's recursion for the third branch"""
    if n == 0:
        return 0
    L = n + 6
    p0, p1 = np.zeros(L, np.int64), np.zeros(L, np.int64)
    p0[1] = 1
    p1[0], p1[3] = 1, 1
    j = np.arange(1, L, dtype=np.int64)
    for m in range(1, n):
        d = j * p1[1:] % p
        q = np.zeros(L, np.int64)
        q[:L - 1] += d
        q[3:] -= 8 * d[:L - 3] % p
        q[2:] += (16 * m + 9) % p * p1[:L - 2] % p
        q[1:] -= 4 * m * (2 * m + 1) % p * p0[:L - 1] % p
        p0, p1 = p1, q % p
    return int(p1[0])


def sums(p, odd, shift=0):
    """Σ_k φ(k)·θ_r(k)/θ_0 (or ϑ) for φ = (·/π₁)₆ and for φ̄, with π̄₁ and w₁, at b′ moved by 6p² times shift"""
    a, b_ = primary(p)
    b, w1 = point(p)
    b += 6 * p * p * shift
    th0 = theta_r(p, 0, b)
    pw = [pow((-w1 * w1) % p, j, p) for j in range(6)]
    s = [0j, 0j]
    for k in range(1, p):
        j = pw.index(pow(k, (p - 1) // 6, p))
        if odd:
            v = odd_theta(p, next(x for x in range(k, 3 * p, p) if x % 2), b) / th0
        else:
            v = theta_r(p, next(x for x in range(k, 7 * p, p) if x % 6 == 1), b) / th0
        s[0] += v * Z6 ** j
        s[1] += v * Z6 ** (5 * j)
    return s, -(a + b_ * W.conjugate()), -(a + b_ * W)


def normal(p):
    """the shift that makes b′ ≡ 9 mod 36"""
    return next(s for s in range(6) if (point(p)[0] + 6 * p * p * s) % 36 == 9)


def square(x):
    return abs(x - round(x)) < 1e-6 and round(x) >= 0 and math.isqrt(round(x)) ** 2 == round(x)


def sha(pari, k):
    E = pari.ellinit([0, 0, 0, 0, k])
    return float(pari.lfun(E, 1)) / float(pari.ellbsd(E))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=6000)
    ap.add_argument("--lmax", type=int, default=2000)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.set_real_precision(30)
    c = {k: 0 for k in ("n", "sq", "ln", "l", "lc", "six", "sixc", "six_n", "tz", "tzc", "tn", "t", "tc", "z", "zn",
                        "s", "sc", "s_n", "on", "osq", "oln", "ol", "olc", "oe", "oe_n", "oz", "ozn",
                        "os", "osc", "os_n", "oec", "oem", "ou", "oum", "ouc_n", "ouc", "oucc")}
    for p in (p for p in range(19, args.max, 18) if isprime(p)):
        odd = p % 36 == 19
        (r1, r5), pib, pi1 = sums(p, odd, normal(p) if odd else 0)
        nrm = 4 if odd else 9
        S, S5 = abs(r1) ** 2 / (nrm * p ** (1 / 6)), abs(r5) ** 2 / (nrm * p ** (5 / 6))
        f6, f3 = math.factorial((p - 1) // 6) % p, math.factorial((p - 1) // 3) % p
        ratio = f3 * pow(f6, -1, p) % p
        if odd:
            k1, k5 = (p - 19) // 12, (5 * p - 23) // 12
            x1, x5 = rvz_c((p - 7) // 12, p), rvz_c((5 * p - 11) // 12, p)
            pre = "o"
        else:
            k1, k5 = (p - 25) // 12, (5 * p - 29) // 12
            x1, x5 = rvz_b((p - 1) // 36, p), rvz_b(5 * (p - 1) // 36, p)
            pre = ""
        c[pre + "n"] += 1
        c[pre + "sq"] += square(S) and square(S5)
        if p < args.lmax:
            sg = 1 if odd else -1
            h1, h5 = sha(pari, sg * 432 * p ** 5), sha(pari, sg * 432 * p)
            c[pre + "ln"] += 1
            c[pre + "l"] += abs(S - h1) < 1e-8 and abs(S5 - h5) < 1e-8
            c[pre + "lc"] += abs(S - h5) < 1e-8 and abs(S5 - h1) < 1e-8
        S, S5 = round(S), round(S5)
        for s_, x, k, inv in ((S, x1, k1, False), (S5, x5, k5, True)):
            c[pre + "zn"] += s_ == 0
            c[pre + "z"] += s_ == 0 and x == 0
            if s_:
                r = ratio if not inv else pow(ratio, -1, p)
                c[pre + "s_n"] += 1
                c[pre + "s"] += (s_ - pow(-3, k, p) * pow(r, 4, p) * x * x) % p == 0
                c[pre + "sc"] += (s_ - pow(-3, k, p) * pow(r, -4, p) * x * x) % p == 0
        if odd:
            a, b_ = primary(p)
            sig = -sign4((-a, -b_))
            (m1, m5), _, _ = sums(p, True, normal(p) + 1)

            def six(sign, v1, v5):
                return all(abs(r ** 6 - sign * 64 * s_ ** 3 * pib ** e) < 1e-6 * abs(r) ** 6
                           for s_, r, e in ((S, v1, 1), (S5, v5, 5)) if s_)

            if S or S5:
                c["oe_n"] += 1
                c["oe"] += six(sig, r1, r5)
                c["oec"] += six(-sig, r1, r5)
                c["oem"] += six(sig, m1, m5)
            U, Um = r1 * r5 / (4 * pib), m1 * m5 / (4 * pib)
            u = round(U.real)
            c["ou"] += abs(U.imag) < 1e-6 and abs(U.real - u) < 1e-6 and u * u == S * S5
            c["oum"] += u != 0 and abs(Um.imag) < 1e-6 and abs(Um.real - round(Um.real)) < 1e-6
            if u:
                rhs = pow(-3, (p - 7) // 4, p) * x1 * x5
                c["ouc_n"] += 1
                c["ouc"] += (u - sig * rhs) % p == 0
                c["oucc"] += (u + sig * rhs) % p == 0
            continue
        eps = sym_int(pow(-3, (p - 1) // 4, p), p)
        for s_, r, e in ((S, r1, 1), (S5, r5, 5)):
            if s_:
                c["six_n"] += 1
                c["six"] += abs(r ** 6 - eps * 729 * s_ ** 3 * pib ** e) < 1e-6 * abs(r) ** 6
                c["sixc"] += abs(r ** 6 - eps * 729 * s_ ** 3 * pi1 ** e) < 1e-6 * abs(r) ** 6
        T, Tc = r1 * r5 / (9 * pib), r1 * r5 / (9 * pi1)
        c["tz"] += abs(T.imag) < 1e-6 and abs(T.real - round(T.real)) < 1e-6 and round(T.real) ** 2 == S * S5
        c["tzc"] += abs(Tc.imag) < 1e-6 and abs(Tc.real - round(Tc.real)) < 1e-6 and S * S5 > 0
        t = round(T.real)
        if t:
            c["tn"] += 1
            c["t"] += (9 * t - x1 * x5) % p == 0
            c["tc"] += (9 * t + x1 * x5) % p == 0
    print(f"# primes p ≡ 1 mod 36 below {args.max:,}: {c['n']}; p ≡ 19 mod 36: {c['on']}")
    print(f"(22) S and S' squares at {c['sq']} of {c['n']}; the analytic orders of Ш of y² = x³ − 432p⁵ and "
          f"y² = x³ − 432p by PARI at {c['l']} of the {c['ln']} below {args.lmax:,}, swapped (control) at {c['lc']}")
    print(f"(22) R_φ⁶ = ε·3⁶·S³·π̄₁ and R_φ̄⁶ = ε·3⁶·S'³·π̄₁⁵ at {c['six']} of the {c['six_n']} nonzero; with π₁ "
          f"(control) at {c['sixc']}")
    print(f"(22) T = R_φ·R_φ̄/(9π̄₁) an integer with T² = S·S' at {c['tz']} of {c['n']}; with π₁ (control) at "
          f"{c['tzc']}. 9T ≡ B·B mod p at {c['t']} of the {c['tn']} with T ≠ 0; with −B·B (control) at {c['tc']}")
    print(f"(22) S, S' ≡ (−3)^k·(factorial ratio)⁴·B² mod p at {c['s']} of the {c['s_n']} nonzero; p divides B at "
          f"{c['z']} of the {c['zn']} zeros; ratio inverted (control) at {c['sc']}")
    print(f"(23) S and S' squares at {c['osq']} of {c['on']}; the analytic orders of Ш of y² = x³ + 432p⁵ and "
          f"y² = x³ + 432p by PARI at {c['ol']} of the {c['oln']} below {args.lmax:,}, swapped (control) at "
          f"{c['olc']}")
    print(f"(23) with b′ ≡ 9 mod 36, V_φ⁶ = σ·4³·S³·π̄₁ and V_φ̄⁶ = σ·4³·S'³·π̄₁⁵ at {c['oe']} of the {c['oe_n']} "
          f"with a nonzero; −σ (control) at {c['oec']}; b′ moved by 6p² (control) at {c['oem']}")
    print(f"(23) T = V_φ·V_φ̄/(4π̄₁) an integer with T² = S·S' at {c['ou']} of {c['on']}; b′ moved by 6p² (control), "
          f"an integer at {c['oum']} of the {c['ouc_n']} with T ≠ 0. T ≡ σ·(−3)^((p−7)/4)·c·c mod p at {c['ouc']} of "
          f"the {c['ouc_n']}; −σ (control) at {c['oucc']}")
    print(f"(23) S, S' ≡ (−3)^k·(factorial ratio)⁴·c² mod p at {c['os']} of the {c['os_n']} nonzero; p divides c at "
          f"{c['oz']} of the {c['ozn']} zeros; ratio inverted (control) at {c['osc']}")


if __name__ == "__main__":
    main()
