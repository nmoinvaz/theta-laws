"""q-expansion congruences behind the P-model (mod p^2, first 60 coefficients), p >= 5:
(1) E_k = (1+p) (E2 - p E2(q^p))  with k = 2 + p(p-1)         [control: without the factor 1+p]
(2) E_{p-1}^p = 1                                              [control: E_{p-1} itself, mod p^2]
(3) E_{p+1} = E2 mod p                                         [control: E_{p+3}]
(4) E_{p-1} = 1 mod p                                          [control: E_{p+1}]
"""

from fractions import Fraction as Fr
from sympy import bernoulli

N = 60


def sigma(n, k):
    return sum(d**k for d in range(1, n + 1) if n % d == 0)


def E(k):
    b = bernoulli(k)
    c = Fr(-2 * k) / Fr(int(b.p), int(b.q))
    return [Fr(1)] + [c * sigma(n, k - 1) for n in range(1, N)]


def mul(A, B):
    out = [Fr(0)] * N
    for i, x in enumerate(A):
        for j, y in enumerate(B[: N - i]):
            out[i + j] += x * y
    return out


def red(F, mod):
    """vector of residues, None if a denominator is divisible by the prime"""
    r = []
    for x in F:
        if x.denominator % mod[0] == 0:
            return None
        r.append(x.numerator * pow(x.denominator, -1, mod[1]) % mod[1])
    return r


def run():
    tot = {1: [0, 0, 0], 2: [0, 0, 0], 3: [0, 0, 0], 4: [0, 0, 0]}
    for p in (5, 7, 11, 13, 17, 19):
        m2 = (p, p * p)
        k = 2 + p * (p - 1)
        Ek, E2 = E(k), E(2)
        E2p = [Fr(0)] * N
        for n in range(0, N, p):
            E2p[n] = E2[n // p]
        rhs = [(1 + p) * (a - p * b) for a, b in zip(E2, E2p)]
        ok1 = red([a - b for a, b in zip(Ek, rhs)], m2) == [0] * N
        c1 = red([a - b for a, b in zip(Ek, [a - p * b for a, b in zip(E2, E2p)])], m2) == [0] * N
        tot[1][0] += ok1
        tot[1][1] += c1
        tot[1][2] += 1
        Ep = E(p - 1)
        pw = [Fr(1)] + [Fr(0)] * (N - 1)
        for _ in range(p):
            pw = mul(pw, Ep)
        ok2 = red([a - (1 if i == 0 else 0) for i, a in enumerate(pw)], m2) == [0] * N
        c2 = red([a - (1 if i == 0 else 0) for i, a in enumerate(Ep)], m2) == [0] * N
        tot[2][0] += ok2
        tot[2][1] += c2
        tot[2][2] += 1
        ok3 = (
            red([a - b for a, b in zip(E(p + 1), E2)], m2[:1] * 2) == [0] * N
            if False
            else all(x % p == 0 for x in red([a - b for a, b in zip(E(p + 1), E2)], (p, p)))
        )
        c3 = all(x % p == 0 for x in red([a - b for a, b in zip(E(p + 3), E2)], (p, p)))
        tot[3][0] += ok3
        tot[3][1] += c3
        tot[3][2] += 1
        ok4 = all(x % p == (1 if i == 0 else 0) for i, x in enumerate(red(Ep, (p, p))))
        c4 = all(x % p == (1 if i == 0 else 0) for i, x in enumerate(red(E(p + 1), (p, p))))
        tot[4][0] += ok4
        tot[4][1] += c4
        tot[4][2] += 1
        print(f"p={p}: (1) {ok1} ctrl {c1}; (2) {ok2} ctrl {c2}; (3) {ok3} ctrl {c3}; (4) {ok4} ctrl {c4}")
    for i in tot:
        print(f"check ({i}): pass {tot[i][0]}/{tot[i][2]}, control passes {tot[i][1]}")


run()
