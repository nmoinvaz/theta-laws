"""Checks of the cited reciprocity laws of the ternary Lean library, as they are stated there.

lean/ThetaLaws/Ternary takes four classical laws as hypotheses: `JacobiReciprocity`, `SecondSupplement` and
`BiquadraticReciprocity` in `Law26Hyp` (Biquadratic.lean), and `Reciprocity7` (Twists45.lean). If a statement were
mistyped into a false one, every theorem resting on it would hold vacuously. This script tests each formal statement
over a range, with Lean's semantics, and checks that a corrupted copy of each fails. Euler's criterion, the fourth
law of `Law26Hyp`, is proved in Lean (`Models.eulerCriterion`).

1. `JacobiReciprocity`: every prime p ≡ 1 (mod 4) below P, every odd n below N, every h mod n.
2. `SecondSupplement`: every odd prime below Q.
3. `Reciprocity7`: every prime p ≡ 3 (mod 4), p ≠ 7, below Q.
4. `BiquadraticReciprocity`: every pair of primary Gaussian primes of norm at most B with distinct norms, and every
   pair of units.
"""

from math import gcd

P, N, Q, B = 800, 800, 1_000_000, 5_000


def primes_below(n):
    s = bytearray([1]) * n
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n) if s[i]]


PR = primes_below(max(P, Q, B) + 1)
PRS = set(PR)


def jacobi(p_mod4=(1,)):
    """counterexamples to the formal statement, with p restricted to the residues mod 4 given"""
    bad = 0
    tested = 0
    for p in PR:
        if p >= P or p % 4 not in p_mod4:
            continue
        for n in range(1, N, 2):
            if not any((p - h * h) % n == 0 and gcd(h, n) == 1 for h in range(n)):
                continue
            tested += 1
            if pow(n, (p - 1) // 2, p) != 1 % p:
                bad += 1
    return tested, bad


def second(good=(1, 7)):
    bad = 0
    tested = 0
    for p in PR:
        if p >= Q or p % 2 == 0:
            continue
        tested += 1
        e = 1 if p % 8 in good else -1
        if (pow(2, (p - 1) // 2, p) - e) % p:
            bad += 1
    return tested, bad


def leg7(n):
    return 1 if n % 7 in (1, 2, 4) else 0 if n % 7 == 0 else -1


def rec7(sign=1):
    bad = 0
    tested = 0
    for p in PR:
        if p >= Q or p % 4 != 3 or p == 7:
            continue
        tested += 1
        if (pow(7, (p - 1) // 2, p) + sign * leg7(p)) % p:
            bad += 1
    return tested, bad


# Gaussian integers as pairs, with Lean's `ZI` definitions

def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def norm(x):
    return x[0] * x[0] + x[1] * x[1]


def divides(m, x):
    """`ModEq`-style divisibility: x = m g for some Gaussian integer g"""
    n = norm(m)
    a, b = gmul(x, (m[0], -m[1]))
    return a % n == 0 and b % n == 0


def gmod(x, m):
    n = norm(m)
    a, b = gmul(x, (m[0], -m[1]))
    q = ((2 * a + n) // (2 * n), (2 * b + n) // (2 * n))
    return gsub(x, gmul(m, q))


def gpow_mod(x, k, m):
    r = (1, 0)
    x = gmod(x, m)
    while k:
        if k & 1:
            r = gmod(gmul(r, x), m)
        x = gmod(gmul(x, x), m)
        k >>= 1
    return r


UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1)]


def irred(x):
    n = norm(x)
    if n in PRS:
        return True
    q = int(round(n ** 0.5))
    return q * q == n and q in PRS and q % 4 == 3 and (x[0] == 0 or x[1] == 0)


def primary(x):
    return norm(x) != 1 and divides((-2, 2), gsub(x, (1, 0)))


def biquadratic(with_sign=True):
    r = int(B ** 0.5) + 1
    prim = [(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1)
            if 1 < norm((a, b)) <= B and irred((a, b)) and primary((a, b))]
    bad = 0
    tested = 0
    for lam in prim:
        for pi in prim:
            if norm(lam) == norm(pi):
                continue
            kl, kp = (norm(lam) - 1) // 4, (norm(pi) - 1) // 4
            rl = gpow_mod(lam, kp, pi)
            rp = gpow_mod(pi, kl, lam)
            us = [u for u in UNITS if divides(pi, gsub(rl, u))]
            ws = [w for w in UNITS if divides(lam, gsub(rp, w))]
            s = (-1) ** (kl * kp) if with_sign else 1
            for u in us:
                for w in ws:
                    tested += 1
                    if u != (w[0] * s, w[1] * s):
                        bad += 1
    return len(prim), tested, bad


if __name__ == "__main__":
    t, b = jacobi()
    print(f"1. JacobiReciprocity, p < {P}, odd n < {N}: {t} pairs (p, n) meet the hypotheses, {b} fail")
    t, b = jacobi((1, 3))
    print(f"   control, p ≡ 3 (mod 4) allowed: {t} pairs, {b} fail")
    assert b > 0
    t, b = second()
    print(f"2. SecondSupplement, odd p < {Q}: {t} primes, {b} fail")
    t, bc = second((1, 3))
    print(f"   control, 3 for 7 in the residues: {t} primes, {bc} fail")
    assert b == 0 and bc > 0
    t, b = rec7()
    print(f"3. Reciprocity7, p ≡ 3 (mod 4), p ≠ 7, p < {Q}: {t} primes, {b} fail")
    t, bc = rec7(-1)
    print(f"   control, (p/7) subtracted: {t} primes, {bc} fail")
    assert b == 0 and bc > 0
    n, t, b = biquadratic()
    print(f"4. BiquadraticReciprocity, norm ≤ {B}: {n} primary primes, {t} pairs with their units, {b} fail")
    n, t, bc = biquadratic(False)
    print(f"   control, the sign (-1)^((Nλ-1)/4 (Nπ-1)/4) dropped: {t} pairs, {bc} fail")
    assert b == 0 and bc > 0
    t, b = jacobi()
    assert b == 0
    print("all four statements hold on their ranges; each corrupted copy fails")
