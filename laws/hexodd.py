"""Law 31: the theta value of L(E^(−2n), 1) at n ≡ 3 mod 4, with its sign, and the count identity behind it.

Let n ≡ 3 mod 4 be squarefree with every p | n ≡ 1 mod 3, and take b, τ, q, q_p, h, v, h_p, v_p, ν_p and Q_q as
in (30). Then (k/n) is odd, θ(τ) and θ(τ + ½) vanish, and the theta series twisted by (−4/k) takes their place:

    (31) Σ_{k∈Z} (−4/k)(k/n) e^(πik²τ/2) = ¼·θ₃(√−3)·(2/q)₃·i^((b+1)/2)·(−1)^((v−1)/2)·∏_p ν_p·(I(2n) − J(2n))·Q_q
         J′(m) − 3K′(m) = J(2m) − I(2m)   at every m ≡ 1 mod 3

Here i is complex. The left side moves by i when b moves by 2n², as i^((b+1)/2) does, so the line holds at every
odd b with b² ≡ −3 mod 4n². The number of p ≡ 7 mod 12 is odd, so ∏ ν_p = ±i. The sign (−1)^((v−1)/2) is that of
v of q, not the product of those of the v_p. By the second line, the first has the shape of the second line of
(30), −¼·θ₃(√−3)·(2/q)₃·∏ν_p·(J′(n) − 3K′(n))·Q_q, times i^((b+1)/2)·(−1)^((v−1)/2).

The script checks the second line at every m below --count by FFT, and the first at every n below --max with one to
three prime factors, at every b.

Controls: the second line at m ≡ 2 mod 3; with the sign of its right side flipped. The first line without
(−1)^((v−1)/2); with the product of (−1)^((v_p−1)/2) in its place; without (h_p + 2)(v_p − 1)/4 in ν_p at
p ≡ 7 mod 12. Where I(2n) = J(2n) both sides vanish, so every control of the first line holds there.

usage: uv run --with numpy --with mpmath python laws/hexodd.py [--max 30000] [--count 4000000] [--jobs 4]
"""

import argparse
import itertools
import math
from collections import Counter
from multiprocessing import Pool

import numpy as np

from common import isprime, jacobi
from hexagon import S3, T3, half_product, prime_over
from hexcomposite import crt, nu
from hexsign import bval
from hexsign_count import count, cubic
from hexsign_twist import hv_of


def theta4(n, b):
    """Σ_{k∈Z} (−4/k)(k/n) e^(πik²τ/2) at τ = (b + √−3)/(2n²); the phase k²·b mod 8n² split so int64 cannot overflow"""
    m = 8 * n * n
    k = np.arange(1, 8 * n + 1, 2, dtype=np.int64)
    ch = np.array([jacobi(j, n) for j in range(n)])[k % n] * np.where(k % 4 == 1, 1, -1)
    x = k * k % m
    b1, b0 = divmod(b % m, 1 << 20)
    ph = ((x * b1 % m) * (1 << 20) + x * b0) % m
    damp = np.exp(-np.pi * S3 * k.astype(float) ** 2 / (4 * n * n))
    return complex(2 * np.sum(ch * np.exp(2j * np.pi * ph / m) * damp))


def identity(top):
    """the second line at every m < top: tallies by m mod 3, with its sign and flipped"""
    size = 1 << (6 * top + 3).bit_length()
    U = {}
    for a in (1, 2, 3, 4, 6, 9, 36):
        t = np.zeros(2 * top + 1)
        x = np.arange(0, math.isqrt(2 * top // a) + 1)
        t[a * x * x] += np.where(x == 0, 1, 2)
        U[a] = np.fft.rfft(t, size)

    def r(a, b, c):
        return np.rint(np.fft.irfft(U[a] * U[b] * U[c], size)[:2 * top + 1]).astype(np.int64)

    m = np.arange(1, top)
    lhs = r(1, 3, 6)[m] - 3 * r(1, 2, 9)[m]
    rhs = r(1, 4, 9)[2 * m] - r(1, 1, 36)[2 * m]
    return {k: (int((m % 3 == k).sum()), int((lhs == rhs)[m % 3 == k].sum()), int((lhs == -rhs)[m % 3 == k].sum()))
            for k in (1, 2)}


def check(ps):
    """the tallies of every b at n = ∏ ps"""
    n = math.prod(ps)
    sq = [p * p for p in ps]
    base = [bval(p) for p in ps]
    E = count(2 * n, 1, 36) - count(2 * n, 4, 9)
    kind = "·".join(sorted(str(p % 12) for p in ps))
    c = Counter()
    for signs in itertools.product((1, -1), repeat=len(ps)):
        b = crt([s * r % m for s, r, m in zip(signs, base, sq)], sq)
        b = b if b % 2 else b + n * n                                   # odd, b² ≡ −3 mod 4n²
        qs = [prime_over(p, b) for p in ps]
        q = math.prod(qs)
        Q = half_product(n, q)
        h, v = hv_of(q)
        own = [hv_of(x) for x in qs]
        cube = math.prod(cubic(p, x) for p, x in zip(ps, qs))
        val = theta4(n, b)
        rest = T3 / 4 * cube * 1j ** ((b + 1) // 2 % 4) * E * Q        # exponent mod 4: a large one loses the phase
        nus = math.prod(nu(p, *x) for p, x in zip(ps, own))
        sv = -1 if v % 4 == 3 else 1
        tol = 1e-6 * abs(T3 * Q)
        c["rows"] += 1
        c[kind] += 1
        c["zero"] += E == 0
        c["law"] += abs(val - rest * sv * nus) < tol
        c["cv"] += abs(val - rest * nus) < tol
        c["cown"] += abs(val - rest * math.prod(-1 if x[1] % 4 == 3 else 1 for x in own) * nus) < tol
        c["cf"] += abs(val - rest * sv * math.prod(nu(p, *x, flip=False) for p, x in zip(ps, own))) < tol
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=30000)
    ap.add_argument("--count", type=int, default=4000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    t = identity(args.count)
    print(f"(31) J′(m) − 3K′(m) = J(2m) − I(2m) at every m < {args.count:,}: m ≡ 1 mod 3 at {t[1][1]:,} of "
          f"{t[1][0]:,}, with the sign flipped (control) at {t[1][2]:,}; m ≡ 2 mod 3 (control) at {t[2][1]:,} of "
          f"{t[2][0]:,}")
    ps = [p for p in range(7, args.max, 6) if isprime(p)]
    small = [p for p in ps if p <= args.max // 7]
    jobs = [list(t) for k in (1, 2, 3) for t in itertools.combinations(ps if k == 1 else small, k)
            if math.prod(t) < args.max and math.prod(t) % 4 == 3]
    c = Counter()
    with Pool(args.jobs) as pool:
        for x in pool.imap_unordered(check, jobs, chunksize=4):
            c += x
    kinds = ", ".join(f"{k}: {c[k]}" for k in sorted(c, key=lambda k: (len(k), k)) if k[0] in "17")
    print(f"# squarefree n < {args.max:,}, n ≡ 3 mod 4, with 1 to 3 prime factors, all ≡ 1 mod 3: {len(jobs)} n, "
          f"{c['rows']} (n, b); by factors mod 12: {kinds}; I(2n) = J(2n) at {c['zero']}")
    print(f"(31) Σ (−4/k)(k/n) e^(πik²τ/2) = ¼·θ₃(√−3)·(2/q)₃·i^((b+1)/2)·(−1)^((v−1)/2)·∏ν_p·(I(2n) − J(2n))·Q_q "
          f"at {c['law']} of {c['rows']}; without (−1)^((v−1)/2) (control) at {c['cv']}; with ∏(−1)^((v_p−1)/2) "
          f"(control) at {c['cown']}; without (h_p + 2)(v_p − 1)/4 (control) at {c['cf']}")


if __name__ == "__main__":
    main()
