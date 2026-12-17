"""Finite checks for proofs/twists-28.md: the second line of (31), (28) squared and the first line of (26).

1. The second line of (31) as an identity of theta products in M_3/2(144): the two sides, checked against direct
   counts and against each other to q^400, past the Sturm bound 36.
2. The counts behind the first line of (26), at every prime p ≡ 1 mod 12 below 20,000: J ≡ 4 [3 | a] (mod 8) and
   K ≡ 0 (mod 4), with p = a² + b², a odd; (−3/p)_4 = −1 ⇔ 3 | a; (2h/p) = (−3/p)_4 with p = h² + 3v², h ≡ 1 mod 3.
3. End to end at the primes p ≡ 1 mod 12 below 500: PARI's analytic Ш of E^(p) and E^(−2p) against
   ((J − 2K)/4)² and ((J′ − 3K′)/8)².

usage: uv run -q --with cypari2 python proofs/twists-28/check28.py
"""
import math

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(40)


def count(a, b, c, top):
    """r(n) for the diagonal form a x² + b y² + c z², n ≤ top"""
    r = [0] * (top + 1)
    for x in range(-math.isqrt(top // a), math.isqrt(top // a) + 1):
        for y in range(-math.isqrt(top // b), math.isqrt(top // b) + 1):
            s = a * x * x + b * y * y
            if s > top:
                continue
            for z in range(-math.isqrt((top - s) // c), math.isqrt((top - s) // c) + 1):
                r[s + c * z * z] += 1
    return r


def part1(top=400):
    pari("T = mfTheta();")
    pari("t(a) = mfbd(T, a);")
    pari("P(a, b, c) = mfmul(mfmul(a, b), c);")
    pari("L1 = mflinear([t(2), t(18)], [1, -1]); L = mflinear([P(L1, t(6), t(12)), P(L1, t(36), t(18))], [1, -3]);"
         " e3 = mflinear([t(4), t(36)], [1, -1]); o3 = mflinear([T, t(4), t(9), t(36)], [1, -1, -1, 1]);"
         " z0 = t(36); z1 = mflinear([t(9), t(36)], [1, -1]);"
         " Jp = mfmul(e3, mflinear([mfmul(e3, z0), mfmul(o3, z1)], [1, 1]));"
         " Ip = mfmul(t(36), mflinear([mfmul(e3, e3), mfmul(o3, o3)], [1, 1]));"
         " R = mflinear([Jp, Ip], [1, -1]);")
    cl = [int(v) for v in pari(f"mfcoefs(L, {top})")]
    cr = [int(v) for v in pari(f"mfcoefs(R, {top})")]
    rI, rJ = count(1, 1, 36, top), count(1, 4, 9, top)
    rJp, rKp = count(1, 3, 6, top), count(1, 2, 9, top)
    want_l = [0] * (top + 1)
    want_r = [0] * (top + 1)
    for n in range(top + 1):
        if n % 6 == 2:
            want_l[n] = rJp[n // 2] - 3 * rKp[n // 2]
            want_r[n] = rJ[n] - rI[n]
    print("1. levels and characters of the two sides:", pari("mfparams(L)[1..3]"), pari("mfparams(R)[1..3]"))
    print(f"   left side = Σ_(m ≡ 1 mod 3) (J′(m) − 3K′(m)) q^(2m): {cl == want_l};"
          f" right side = Σ_(n ≡ 2 mod 6) (J(n) − I(n)) q^n: {cr == want_r}; equal to q^{top}: {cl == cr}")


def quartic(a, p):
    """a^((p−1)/4) mod p as ±1, for a a square mod p"""
    v = pow(a % p, (p - 1) // 4, p)
    return 1 if v == 1 else -1 if v == p - 1 else None


def part2(top=20000):
    rJ, rK = count(1, 4, 9, top), count(1, 9, 16, top)
    rows = ok_j = ok_k = ok_q = ok_h = 0
    for p in range(13, top + 1, 12):
        if not pari.isprime(p):
            continue
        rows += 1
        a = next(x for x in range(1, math.isqrt(p) + 1, 2) if math.isqrt(p - x * x) ** 2 == p - x * x)
        h, v = next((x, y) for y in range(1, math.isqrt(p // 3) + 1) for x in (math.isqrt(p - 3 * y * y),
                    -math.isqrt(p - 3 * y * y)) if x * x + 3 * y * y == p and x % 3 == 1)
        ok_j += rJ[p] % 8 == 4 * (a % 3 == 0)
        ok_k += rK[p] % 4 == 0
        ok_q += (quartic(-3, p) == -1) == (a % 3 == 0)
        ok_h += int(pari.kronecker(2 * h, p)) == quartic(-3, p)
    print(f"2. primes p ≡ 1 mod 12 below {top}: {rows}; J ≡ 4 [3 | a] mod 8 at {ok_j}; K ≡ 0 mod 4 at {ok_k};"
          f" (−3/p)_4 = −1 ⇔ 3 | a at {ok_q}; (2h/p) = (−3/p)_4 at {ok_h}")


def part3(top=500):
    rJ, rK = count(1, 4, 9, top), count(1, 9, 16, top)
    rJp, rKp = count(1, 3, 6, top), count(1, 2, 9, top)
    out = []
    for p in range(13, top + 1, 12):
        if not pari.isprime(p):
            continue
        s1 = pari(f"my(e = ellinit([0, 0, 0, 0, {p ** 3}])); lfun(e, 1) / ellbsd(e)")
        s2 = pari(f"my(e = ellinit([0, 0, 0, 0, {-8 * p ** 3}])); lfun(e, 1) / ellbsd(e)")
        w1 = ((rJ[p] - 2 * rK[p]) / 4) ** 2
        w2 = ((rJp[p] - 3 * rKp[p]) / 8) ** 2
        out.append((p, abs(float(s1) - w1) < 1e-20, abs(float(s2) - w2) < 1e-20, round(float(s1)), round(float(s2))))
    print(f"3. analytic Ш of E^(p) and E^(−2p) against ((J − 2K)/4)² and ((J′ − 3K′)/8)², p < {top}:",
          all(r[1] and r[2] for r in out), f"({len(out)} primes); (p, Ш, Ш′):", [(r[0], r[3], r[4]) for r in out])


if __name__ == "__main__":
    part1()
    part2()
    part3()
