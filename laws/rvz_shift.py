"""Law 174: the shift by (p + 1)/2 in Rodriguez Villegas and Zagier's recursions over Q(√−3) and Q(√−7).

Over Q(√−3), RVZ 1995: b_0 = 1, b_1 = 9x², c_0 = x, c_1 = 1 + x³, and for both
s_(n+1) = (1 − 8x³) s_n' + (16n + 9) x² s_n − 4n(2n + 1) x s_(n−1). These are 𝒟^[n] F_b/(G^n F_b) for F_b = η(3τ)³
and 𝒟^[n] F_c/(G^n F_b) for F_c = aη/6, at x = t = a/2c (proofs/cubic.md, law (47)). Over Q(√−7), RVZ 1992 (5):
b_0 = 1/2, b_1 = 1, 21 b_(k+1) = ((32kx − 56k + 42) − (x − 7)(64x − 7) d/dx) b_k − 2k(2k − 1)(11x + 7) b_(k−1), with
x = 441 B⁸/A² + 7/64, B = Σ_(n odd > 0) q^(n²/8), A = 2E₂(2τ) − E₂(τ). With h = (p − 1)/2, p ≥ 5,

    (174) b_(n+h+1) ≡ (2n + 2) K b_n, c_(n+h+1) ≡ (2n + 2) K c_n, K = b_(h+1)/2, b_h ≡ λ H₃     mod (p, H₃(x))
          b_(k+h+1) ≡ (2k + 1) K b_k, K = 2 b_(h+1)                                         mod (p, H₇(x)), p ≠ 7

with H₃ the Hasse polynomial of the Hesse cubic X³ + Y³ + Z³ = 6x XYZ, the coefficient of (XYZ)^(p−1) in its
(p − 1)st power, λ a constant, and H₇ = E_(p−1)/A^h written in x. At the inert p, x = 0 is a root, so the constant
terms, RVZ's b_n(0), c_n(0) and B(2k + 1) = b_k(0), satisfy (171) mod p, and p ∤ K(0).

Controls: 2n + 3 (2k + 2) for 2n + 2 (2k + 1); s_(n+h) for s_(n+h+1); x = 0 at the split p.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/rvz_shift.py [--max-p 102] [--max-inert 400]
"""

import argparse
import math

from inert_taylor import reduces


def primes(lo, hi):
    return [p for p in range(lo, hi) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def add(p, *ps):
    n = max(len(q) for q in ps)
    return [sum(q[i] if i < len(q) else 0 for q in ps) % p for i in range(n)]


def mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return out


def der(a, p):
    return [i * a[i] % p for i in range(1, len(a))] or [0]


def scale(c, a, p):
    return [c * x % p for x in a]


def rvz3(top, init, p):
    """s_0, …, s_top mod p, RVZ 1995"""
    seq = [list(init[0]), list(init[1])]
    for n in range(1, top):
        seq.append(add(p, mul([1, 0, 0, -8], der(seq[n], p), p), mul([0, 0, 16 * n + 9], seq[n], p),
                       mul([0, -4 * n * (2 * n + 1)], seq[n - 1], p)))
    return seq


def rvz7(top, p):
    """b_0, …, b_top mod p, RVZ 1992 (5)"""
    i21 = pow(21, -1, p)
    seq = [[pow(2, -1, p)], [1]]
    for k in range(1, top):
        cur, prev = seq[k], seq[k - 1]
        a = add(p, mul([42 - 56 * k, 32 * k], cur, p), mul([-49, 455, -64], der(cur, p), p),
                mul([-14 * k * (2 * k - 1), -22 * k * (2 * k - 1)], prev, p))
        seq.append(scale(i21, a, p))
    return seq


def hasse3(p):
    """coefficient of (XYZ)^(p−1) in (X³ + Y³ + Z³ − 6x XYZ)^(p−1), mod p"""
    N = p - 1
    out = [0] * (N + 1)
    for m in range(N + 1):
        if (N - m) % 3 == 0:
            a = (N - m) // 3
            out[m] = math.factorial(N) // (math.factorial(a) ** 3 * math.factorial(m)) * (-6) ** m % p
    return out


def hasse7(p):
    """E_(p−1)/A^h at B⁸/A² = (x − 7/64)/441, mod p, from E_(p−1) ≡ 1 and M(Γ₀(2)) = C[A, B⁸]"""
    h = (p - 1) // 2
    L = h // 2 + 2
    A = [1] + [24 * sum(d for d in range(1, n + 1, 2) if n % d == 0) % p for n in range(1, L)]
    tri = [0] * L                                         # B⁸ = q (Σ_k q^(k(k+1)/2))⁸
    k = 0
    while k * (k + 1) // 2 < L:
        tri[k * (k + 1) // 2] += 1
        k += 1
    b8 = [1] + [0] * (L - 1)
    for _ in range(8):
        b8 = mul(b8, tri, p)[:L]
    b8 = ([0] + b8)[:L]
    rem, bpow, coef = [1] + [0] * (L - 1), [1] + [0] * (L - 1), []
    for b in range(h // 2 + 1):
        mono = bpow
        for _ in range(h - 2 * b):
            mono = mul(mono, A, p)[:L]
        c = rem[b] % p
        coef.append(c)
        rem = [(r - c * m) % p for r, m in zip(rem, mono)]
        bpow = mul(bpow, b8, p)[:L]
    i441 = pow(441, -1, p)
    lin, out, up = [-7 * pow(64, -1, p) * i441 % p, i441], [0], [1]
    for c in coef:
        out = add(p, out, scale(c, up, p))
        up = mul(up, lin, p)
    return out


def shift_ok(seq, K, n, a, p, h, H, off=0):
    """H divides s_(n+h+1) − a(n) K s_n, with a(n) = 2n + 1 + δ given as a"""
    return reduces(add(p, seq[n + h + 1 - off], scale(-a, mul(K, seq[n], p), p)), H, p)


def proportional(a, b, p):
    a, b = [c % p for c in a], [c % p for c in b]
    n = max(len(a), len(b))
    a, b = a + [0] * (n - len(a)), b + [0] * (n - len(b))
    i = next(i for i, c in enumerate(b) if c)
    lam = a[i] * pow(b[i], p - 2, p) % p
    return lam != 0 and all((x - lam * y) % p == 0 for x, y in zip(a, b))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-p", type=int, default=102)
    ap.add_argument("--max-inert", type=int, default=400)
    args = ap.parse_args()

    t3 = dict(ok=0, tot=0, c1=0, c2=0, hh=0, np=0)
    t7 = dict(ok=0, tot=0, c1=0, c2=0, np=0)
    for p in primes(5, args.max_p):
        h = (p - 1) // 2
        top = h + 2 * p + 2
        H3 = hasse3(p)
        sb, sc = rvz3(top, ([1], [0, 0, 9]), p), rvz3(top, ([0, 1], [1, 0, 0, 1]), p)
        K = scale(pow(2, -1, p), sb[h + 1], p)
        t3["np"] += 1
        t3["hh"] += proportional(sb[h], H3, p)
        for seq in (sb, sc):
            for n in range(2 * p):
                t3["tot"] += 1
                t3["ok"] += shift_ok(seq, K, n, 2 * n + 2, p, h, H3)
                t3["c1"] += shift_ok(seq, K, n, 2 * n + 3, p, h, H3)
                t3["c2"] += shift_ok(seq, K, n, 2 * n + 2, p, h, H3, off=1)
        if p == 7:
            continue
        H7 = hasse7(p)
        s7 = rvz7(top, p)
        K7 = scale(2, s7[h + 1], p)
        t7["np"] += 1
        for k in range(2 * p):
            t7["tot"] += 1
            t7["ok"] += shift_ok(s7, K7, k, 2 * k + 1, p, h, H7)
            t7["c1"] += shift_ok(s7, K7, k, 2 * k + 2, p, h, H7)
            t7["c2"] += shift_ok(s7, K7, k, 2 * k + 1, p, h, H7, off=1)
    print(f"(174) Q(√−3) in F_p[x] mod H₃, the {t3['np']} primes 5 ≤ p < {args.max_p}, n < 2p, both branches: "
          f"{t3['ok']} of {t3['tot']}; 2n + 3 for 2n + 2 (control): {t3['c1']}; s_(n+h) for s_(n+h+1) (control): "
          f"{t3['c2']}; b_h a multiple of H₃: {t3['hh']} of {t3['np']}")
    print(f"(174) Q(√−7) in F_p[x] mod H₇, the {t7['np']} primes 5 ≤ p < {args.max_p}, p ≠ 7, k < 2p: {t7['ok']} of "
          f"{t7['tot']}; 2k + 2 for 2k + 1 (control): {t7['c1']}; b_(k+h) for b_(k+h+1) (control): {t7['c2']}")

    r = dict(z3=0, n3=0, s3=0, m3=0, k3=0, z7=0, n7=0, s7=0, m7=0, k7=0, pt3=0, pt7=0, ptt3=0, ptt7=0)
    for p in primes(5, args.max_inert):
        h = (p - 1) // 2
        z3 = hasse3(p)[0] % p == 0
        if p % 3 == 2:
            r["n3"] += 1
            r["z3"] += z3
            top = h + 3 * p
            sb, sc = rvz3(top, ([1], [0, 0, 9]), p), rvz3(top, ([0, 1], [1, 0, 0, 1]), p)
            K0 = sb[h + 1][0] * pow(2, -1, p) % p
            r["k3"] += K0 != 0
            for seq in (sb, sc):
                for n in range(top - h):
                    r["ptt3"] += 1
                    r["pt3"] += (seq[n + h + 1][0] - (2 * n + 2) * K0 * seq[n][0]) % p == 0
        else:
            r["m3"] += 1
            r["s3"] += z3
        if p == 7:
            continue
        z7 = hasse7(p)[0] % p == 0
        if pow(p, 3, 7) != 1:
            r["n7"] += 1
            r["z7"] += z7
            top = h + 3 * p
            s7 = rvz7(top, p)
            K0 = 2 * s7[h + 1][0] % p
            r["k7"] += K0 != 0
            for k in range(top - h):
                r["ptt7"] += 1
                r["pt7"] += (s7[k + h + 1][0] - (2 * k + 1) * K0 * s7[k][0]) % p == 0
        else:
            r["m7"] += 1
            r["s7"] += z7
    print(f"(174) at x = 0, p < {args.max_inert}: H₃(0) ≡ 0 at {r['z3']} of the {r['n3']} p ≡ 2 mod 3 and at "
          f"{r['s3']} of the {r['m3']} p ≡ 1 mod 3 (control); H₇(0) ≡ 0 at {r['z7']} of the {r['n7']} p inert in "
          f"Q(√−7) and at {r['s7']} of the {r['m7']} split (control)")
    print(f"(174) at x = 0, the inert p < {args.max_inert}, n + h + 1 ≤ h + 3p: Q(√−3) {r['pt3']} of {r['ptt3']}, "
          f"p ∤ K(0) at {r['k3']} of {r['n3']}; Q(√−7) {r['pt7']} of {r['ptt7']}, p ∤ K(0) at {r['k7']} of {r['n7']}")


if __name__ == "__main__":
    main()
