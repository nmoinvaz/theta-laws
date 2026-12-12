"""Law 30: the theta values of (28) at squarefree n = p₁⋯p_k, with their signs.

Let n ≡ 1 mod 4 be squarefree with every p | n ≡ 1 mod 3. Take b odd with b² ≡ −3 mod 4n², τ = (b + √−3)/(2n²),
q_p the prime over p with q_p² | (b − √−3)/2, and q = ∏ q_p. Write q = (h + v√−3) and q_p = (h_p + v_p√−3) as
ideals, with h, h_p ≡ 1 mod 3. With J(n), K(n), J′(n), K′(n) the counts of (28) at n:

    (30) θ(τ) = (√3/2)·√c₂·θ₄(√−3)·(2/q)₃·ι·(−1)^((h−1)/2)·(J(n) − 2K(n))·Q_q,  ι = 1 at n ≡ 1, ι = i at n ≡ 13 mod 24
         θ(τ + ½) = −¼·θ₃(√−3)·(2/q)₃·∏_p ν_p·(J′(n) − 3K′(n))·Q_q

    ν_p = (2/p)·((h_p + v_p − 2·i_p·v_p)/p)·(−1)^((h_p−1)/2)           at p ≡ 1 mod 12, i_p ≡ ((p − 1)/2)! mod p
    ν_p = i·(−1)^((h_p² + 2h_p)/8 + (v_p² − 1)/8 + (h_p + 2)(v_p − 1)/4)    at p ≡ 7 mod 12

Here i is complex, c₂ = 3 if n ≡ 1 mod 8 and 1 otherwise, (2/q)₃ = ∏ (2/q_p)₃, and Q_q = ∏_{k=1}^{(n−1)/2} κ′·f(k/q)
as in (9). At n = p the lines are those of (28), as (−1)^((h−1)/2) = (3/p)₄ and ν_p = −δ′. At p ≡ 7 mod 12 the
quartic symbol does not exist, and ν_p depends on h_p and v_p mod 8 only. The number of p ≡ 7 mod 12 is even, so
∏ ν_p is real.

The script checks both lines at every n below --max with two to four prime factors, at every b.

Controls: the first line without (−1)^((h−1)/2); with ι = 1; the second line without (h_p + 2)(v_p − 1)/4 at
p ≡ 7 mod 12; with ν_p = i at p ≡ 7 mod 12; with ν_p at p ≡ 1 mod 12 read from h and v of q instead of h_p
and v_p. Where J = 2K or J′ = 3K′ both sides vanish, so every control holds there.

usage: uv run --with numpy --with mpmath python laws/hexcomposite.py [--max 70000] [--jobs 4]
"""

import argparse
import itertools
import math
from collections import Counter
from multiprocessing import Pool

from common import isprime
from hexagon import S3, T3, T4, half_product, prime_over, theta
from hexsign import bval, prodmod
from hexsign_count import count, cubic, leg
from hexsign_twist import hv_of


def crt(rs, ms):
    x, m = 0, 1
    for r, k in zip(rs, ms):
        x += (r - x) * pow(m, -1, k) % k * m
        m *= k
    return x % m


def nu(p, h, v, flip=True):
    """ν_p from h_p, v_p; without the (h + 2)(v − 1)/4 term when flip is False"""
    if p % 12 == 1:
        i = prodmod(1, (p - 1) // 2, p)
        return leg(2, p) * leg(h + v - 2 * i * v, p) * (1 if h % 4 == 1 else -1)
    e = (h * h + 2 * h) // 8 + (v * v - 1) // 8 + ((h + 2) * (v - 1) // 4 if flip else 0)
    return 1j * (-1) ** (e % 2)


def check(ps):
    """the tallies of every b at n = ∏ ps"""
    n = math.prod(ps)
    sq = [p * p for p in ps]
    base = [bval(p) for p in ps]
    D = count(n, 4, 9) - 2 * count(n, 9, 16)
    D2 = count(n, 3, 6) - 3 * count(n, 2, 9)
    c2 = 3 if n % 8 == 1 else 1
    iota = 1 if n % 24 == 1 else 1j
    kind = "·".join(sorted(str(p % 12) for p in ps))
    c = Counter()
    for signs in itertools.product((1, -1), repeat=len(ps)):
        b = crt([s * r % m for s, r, m in zip(signs, base, sq)], sq)
        b = b if b % 2 else b + n * n                                   # odd, b² ≡ −3 mod 4n²
        qs = [prime_over(p, b) for p in ps]
        q = math.prod(qs)
        Q = half_product(n, q)
        cube = math.prod(cubic(p, x) for p, x in zip(ps, qs))
        h, v = hv_of(q)
        own = [hv_of(x) for x in qs]
        sg = 1 if h % 4 == 1 else -1
        th, th2 = theta(n, b), theta(n, b, half=True)
        base1 = S3 / 2 * math.sqrt(c2) * T4 * cube * D * Q
        tol1, tol2 = 1e-6 * abs(T4 * Q), 1e-6 * abs(T3 * Q)
        base2 = -T3 / 4 * cube * D2 * Q
        c["rows"] += 1
        c[kind] += 1
        c["zero"] += D == 0
        c["zero2"] += D2 == 0
        c["l1"] += abs(th - base1 * iota * sg) < tol1
        c["c1s"] += abs(th - base1 * iota) < tol1
        c["c1i"] += abs(th - base1 * sg) < tol1
        c["l2"] += abs(th2 - base2 * math.prod(nu(p, *x) for p, x in zip(ps, own))) < tol2
        c["c2f"] += abs(th2 - base2 * math.prod(nu(p, *x, flip=False) for p, x in zip(ps, own))) < tol2
        c["c2i"] += abs(th2 - base2 * math.prod(nu(p, *x) if p % 12 == 1 else 1j for p, x in zip(ps, own))) < tol2
        c["c2h"] += abs(th2 - base2 * math.prod(nu(p, *(x if p % 12 == 7 else (h, v))) for p, x in zip(ps, own))) < tol2
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=70000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(7, args.max // 7 + 1, 6) if isprime(p)]
    jobs = [list(t) for k in (2, 3, 4) for t in itertools.combinations(ps, k)
            if math.prod(t) < args.max and math.prod(t) % 4 == 1]
    c = Counter()
    with Pool(args.jobs) as pool:
        for x in pool.imap_unordered(check, jobs, chunksize=4):
            c += x
    kinds = ", ".join(f"{k}: {c[k]}" for k in sorted(c) if "·" in k)
    print(f"# squarefree n < {args.max:,}, n ≡ 1 mod 4, with 2 to 4 prime factors, all ≡ 1 mod 3: {len(jobs)} n, "
          f"{c['rows']} (n, b); by factors mod 12: {kinds}; J = 2K at {c['zero']}, J′ = 3K′ at {c['zero2']}")
    print(f"(30) θ(τ) = (√3/2)·√c₂·θ₄(√−3)·(2/q)₃·ι·(−1)^((h−1)/2)·(J − 2K)·Q_q at {c['l1']} of {c['rows']}; "
          f"without (−1)^((h−1)/2) (control) at {c['c1s']}; with ι = 1 (control) at {c['c1i']}")
    print(f"(30) θ(τ + ½) = −¼·θ₃(√−3)·(2/q)₃·∏ν_p·(J′ − 3K′)·Q_q at {c['l2']} of {c['rows']}; without "
          f"(h_p + 2)(v_p − 1)/4 (control) at {c['c2f']}; with ν_p = i at p ≡ 7 mod 12 (control) at {c['c2i']}; "
          f"ν_p at p ≡ 1 mod 12 from h, v of q (control) at {c['c2h']}")


if __name__ == "__main__":
    main()
