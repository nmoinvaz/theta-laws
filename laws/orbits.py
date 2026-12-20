"""Law (195): at a prime p ≡ 1 mod 4 and a character ψ mod p of any order m ∤ 4, the product of the S_ψ(w) of law
(178) over the conjugates of ψ over Q(i) has a fourth power with its sign.

Let p ≡ 1 mod 4, b with b² ≡ −1 mod p², π = x + yi primary with π | b − i, w = (b + i)/(16p²), and S_ψ(w) as in
(188). Let g be a primitive root mod p with g^((p−1)/4) ≡ b, χ(g) = e^(2πi/(p−1)), so that χ^((p−1)/4) is the quartic
φ_p of (185), and ψ = χ^((p−1)a/m) with a prime to m. Let G be the c mod m prime to m with c ≡ 1 mod 4 when 4 | m,
so that the ψ^c, c ∈ G, are the conjugates of ψ over Q(i), and N_ψ = ∏_(c ∈ G) S_ψ^c(w). Then

    (195) N_ψ⁴ = s_m·(i^b)^|G|·2^k·B²·θ₃(i)^(4|G|)·π^(e_ψ),   e_ψ = Σ_(c ∈ G) 4·(1 − ⟨ac/m⟩)

with B an integer, k = −|G|/2 at b even and 3|G| at b odd, ⟨·⟩ the fractional part, and s_m = −1 when m is a power
of 2 and 1 otherwise. At m = 8 it is (193) at a prime, with B = 2T².

Checks: every prime ≡ 1 mod 4 below 3000, every order m ∤ 4 of a character mod p, both parities of b; B an integer
wherever it is below 10⁹.

Controls, counted where they predict a different value: π̄ for π; s_m = 1 at every m; s_m = −1 at every m divisible
by 8; e_ψ of χ̄ for χ, Σ 4·⟨ac/m⟩, where it differs.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/orbits.py
"""

import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from common import isprime  # noqa: E402
from quartic import point  # noqa: E402
from square import TH3  # noqa: E402

TOP = 3000


def two_power(m):
    return m & (m - 1) == 0


def integer_square(t, k):
    """B ≥ 0 with t = 2^k·B², B below 10⁹, or None; −1 when B is too large to test"""
    u = t / 2 ** k
    q = round(math.sqrt(u))
    if q >= 10 ** 9:
        return -1
    return q if abs(u - q * q) < 0.05 * max(1, q) else None


def side(ph):
    """1 or −1 when e^(i·ph) is, else 0"""
    t = math.remainder(ph, 2 * math.pi)
    return 1 if abs(t) < 1e-6 else -1 if abs(abs(t) - math.pi) < 1e-6 else 0


def run(p):
    b0, (x, y) = point(p)
    pi = complex(x, y)
    r = b0 % p
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                           if (p - 1) % q == 0 and isprime(q)))
    if pow(g, (p - 1) // 4, p) != r:
        g = pow(g, -1, p)
    powers = [pow(g, e, p) for e in range(p - 1)]
    m2 = 16 * p * p
    ks = list(range(-10 * p, 10 * p + 1))
    k = np.array(ks, dtype=np.int64)
    chi4 = np.where(k % 2 == 0, 0, np.where(k % 4 == 1, 1, -1))
    gauss = np.exp(-2 * np.pi * k.astype(float) ** 2 / m2)
    res = k % p
    c = Counter()
    for b in (b0 if b0 % 2 else b0 + p * p, b0 if b0 % 2 == 0 else b0 + p * p):
        line = "b odd" if b % 2 else "b even"
        base = np.exp(2j * np.pi * np.array([v * v * b % m2 for v in ks], dtype=float) / m2) * gauss
        S = {}
        for parity, wt in ((1, chi4), (0, np.abs(chi4))):
            W = np.zeros(p, dtype=complex)
            np.add.at(W, res, 0.5 * wt * base)
            S[parity] = (p - 1) * np.fft.ifft(W[powers])
        for m in [d for d in range(3, p) if (p - 1) % d == 0 and d != 4]:
            G = [h for h in range(1, m) if math.gcd(h, m) == 1 and (m % 4 or h % 4 == 1)]
            for a in [a for a in range(1, m) if math.gcd(a, m) == 1]:
                orbit = [a * h % m for h in G]
                if min(orbit) != a:
                    continue
                js = [o * (p - 1) // m for o in orbit]
                vals = [S[j % 2][j] for j in js]
                c[(line, "n")] += 1
                if any(abs(v) < 1e-9 * p for v in vals):
                    c[(line, "zero")] += 1
                    continue
                c[(line, "nz")] += 1
                e = sum(4 * (m - o) for o in orbit) // m
                ph = 4 * sum(np.angle(v) for v in vals)
                lg = 4 * sum(math.log(abs(v)) for v in vals) - 4 * len(G) * math.log(TH3)
                kk = -len(G) / 2 if b % 2 == 0 else 3 * len(G)
                ib = (-1) ** (len(G) // 2) if b % 2 else 1
                sm = -1 if two_power(m) else 1
                sign = side(ph - e * np.angle(pi))
                lr = lg - e * math.log(p) / 2
                B = (integer_square(math.exp(lr), kk) if lr < 200 else -1) if sign else None
                c[(line, "law")] += sign == sm * ib and B is not None
                c[(line, "B tested")] += B is not None and B >= 0
                c[(line, "B large")] += B == -1
                c[(line, "two power")] += two_power(m)
                c[(line, "s=1")] += two_power(m) and sign == ib
                if m % 8 == 0 and not two_power(m):
                    c[(line, "8 | m n")] += 1
                    c[(line, "8 | m")] += sign == -ib
                c[(line, "conj")] += side(ph + e * np.angle(pi)) != 0
                eb = sum(4 * o for o in orbit) // m
                if m % 4 == 0 and eb != e:
                    c[(line, "orient n")] += 1
                    c[(line, "orient")] += side(ph - eb * np.angle(pi)) != 0
                c[(line, f"m {m}")] += 1
    return p, c


def main():
    ps = [p for p in range(13, TOP, 4) if isprime(p)]
    tot = Counter()
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for p, c in pool.imap_unordered(run, ps):
            tot.update(c)
    orders = sorted({int(key[1][2:]) for key in tot if key[1].startswith("m ")})
    print(f"{len(ps)} primes ≡ 1 mod 4 below {TOP:,}; {len(orders)} orders m from {orders[0]} to {orders[-1]}")
    for line in ("b even", "b odd"):
        t = {key[1]: v for key, v in tot.items() if key[0] == line}
        print(f"\n{line}: {t['n']} orbits, {t['nz']} with every S ≠ 0")
        print(f"  (195) at {t['law']} of {t['nz']}; B tested an integer at {t['B tested']}, "
              f"{t['B large']} with B ≥ 10⁹")
        print(f"  controls: s_m = 1 at the {t['two power']} orbits of 2-power order: {t['s=1']}; s_m = −1 at the "
              f"{t['8 | m n']} with 8 | m not a power of 2: {t['8 | m']}; π̄ for π real at {t['conj']}; e_ψ of χ̄ at the "
              f"{t['orient n']} where it differs real at {t['orient']}")


if __name__ == "__main__":
    main()
