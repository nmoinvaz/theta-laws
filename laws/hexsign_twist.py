"""Law 27: the 2-adic tower of M′_p in law (10), and its sign when odd.

For p ≡ 1 mod 12 prime write p = h² + 3v² with h ≡ 1 mod 3, and i ≡ ((p − 1)/2)! mod p. M′_p is the integer of law (10),
θ(τ + ½) = 2·θ₃(√−3)·(2/q)₃·M′_p·Q_q with (M′_p)² = Ш(E^(−2p)). It depends on q, the prime with q² | (b − √−3)/2,
through a factor (2/p) when q is replaced by q̄. Sign v so that q = (h + v√−3):

    (27) M′_p is odd ⇔ (3/p)₄ = −1
         M′_p ≡ ±1 mod 4 when it is odd, with the sign of −h^((p−1)/4)·((h + iv)/p) ∈ {±i} at p ≡ 1 mod 24,
             and with the sign of h^((p−1)/4)·((h − v + 2iv)/p) ∈ {±i} at p ≡ 13 mod 24
         M′_p ≡ 2 mod 4 ⇔ (2/p)₄·((h + |v|)/p)₄·(2/|h − |v||) = −1 at p ≡ 1 mod 24,
             and ⇔ ((h + |v|)/p)₄·(−1/(|v|/2)) = −1 at p ≡ 13 mod 24, when (3/p)₄ = 1

((h + |v|)/p)₄ = (h + |v|)^((p−1)/4) mod p is ±1 as in law (26). At p ≡ 13 mod 24, |v| ≡ 2 mod 4. The first and third
lines certify L(E^(−2p), 1) ≠ 0.

The script computes M′_p at both b, so at q and at q̄, and checks every line at each.

At p ≡ 13 mod 24, replacing q by q̄ negates both M′_p and the right side of the second line. Replacing i by −i
negates the right side alone, so the second line needs i to be the factorial.

Controls: (−3/p)₄ for (3/p)₄, which is law (26)'s first line; the second line without its quadratic symbols; the third
without (2/p)₄ and without (−1/(|v|/2)).

usage: uv run --with numpy --with mpmath python laws/hexsign_twist.py [--max 150000]
"""

import argparse

from common import isprime, jacobi
from hexagon import T3, W, coords, half_product, omega_mod, prime_over, theta
from hexsign import prodmod


def hv_of(q):
    """h, v with q = (h + v√−3) as ideals and h ≡ 1 mod 3"""
    x, y = coords(q)
    for c, d in ((1, 0), (0, 1), (-1, -1)):                             # the units 1, ω, ω² as c + dω
        for s in (1, -1):
            X, Y = s * (x * c - y * d), s * (x * d + y * c - y * d)     # (x + yω)(c + dω)
            if Y % 2 == 0 and (X - Y // 2) % 3 == 1:
                return X - Y // 2, Y // 2                               # x + yω = x − y/2 + (y/2)√−3
    raise ValueError(q)


def mprime(p, b):
    """M′_p at b, with its distance from an integer"""
    q = prime_over(p, b)
    w = omega_mod(q, p)
    c3 = W ** [1, w, w * w % p].index(pow(2, (p - 1) // 3, p))
    m = theta(p, b, half=True) / (2 * T3 * c3 * half_product(p, q))
    return round(m.real), abs(m.real - round(m.real)) + abs(m.imag), q


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=150000)
    args = ap.parse_args()
    c = dict.fromkeys("p rows int zero a ac odd b bi lvl t n1 c1 n13 c13 cert nz".split(), 0)
    for p in (p for p in range(13, args.max, 12) if isprime(p)):
        c["p"] += 1
        i = prodmod(1, (p - 1) // 2, p)
        q43 = pow(3, (p - 1) // 4, p) == 1
        g = 2
        while pow(g, (p - 1) // 3, p) == 1:
            g += 1
        s = (2 * pow(g, (p - 1) // 3, p) + 1) % p
        s = (s - (s * s + 3) * pow(2 * s, -1, p * p)) % (p * p)
        b0 = s if s % 2 else s + p * p                                  # odd, b0² ≡ −3 mod 4p², 0 < b0 < 2p²

        def leg(z):
            return pow(z % p, (p - 1) // 2, p)

        for b in (b0, 2 * p * p - b0):                                  # q and q̄
            M, err, q = mprime(p, b)
            h, v = hv_of(q)
            assert h * h + 3 * v * v == p
            c["rows"] += 1
            c["int"] += err < 1e-4
            c["zero"] += M == 0
            odd = M % 2 == 1
            c["a"] += odd == (not q43)
            c["ac"] += odd == (pow(-3 % p, (p - 1) // 4, p) != 1)
            hq = pow(h % p, (p - 1) // 4, p)
            if odd:
                c["odd"] += 1
                one = M % 4 == 1
                if p % 24 == 1:
                    c["b"] += one == (-hq * leg(h + i * v) % p == i)
                    c["bi"] += one == (-hq % p == i)
                else:
                    c["b"] += one == (hq * leg(h - v + 2 * i * v) % p == i)
                    c["bi"] += one == (hq == i)
            r = -1
            if q43:
                c["lvl"] += 1
                u = abs(v)
                e4 = 1 if pow((h + u) % p, (p - 1) // 4, p) == 1 else -1
                two = M != 0 and M % 4 == 2
                if p % 24 == 1:
                    s2 = 1 if pow(2, (p - 1) // 4, p) == 1 else -1
                    r = s2 * e4 * jacobi(2, abs(h - u))
                    c["n1"] += 1
                    c["c1"] += two == (e4 * jacobi(2, abs(h - u)) == -1)
                else:
                    r = e4 * (1 if (u // 2) % 4 == 1 else -1)
                    c["n13"] += 1
                    c["c13"] += two == (e4 == -1)
                c["t"] += two == (r == -1)
            c["cert"] += r == -1
            c["nz"] += r == -1 and M != 0
    print(f"# primes p ≡ 1 mod 12 below {args.max:,}: {c['p']}, each at both b: {c['rows']} values of M′_p, an integer "
          f"at {c['int']}; M′_p = 0 at {c['zero']}")
    print(f"(27) M′_p odd ⇔ (3/p)₄ = −1 at {c['a']} of {c['rows']}; with (−3/p)₄ (control) at {c['ac']}")
    print(f"(27) M′_p ≡ ±1 mod 4 with the sign of −h^((p−1)/4)·((h + iv)/p) at p ≡ 1 mod 24 and of "
          f"h^((p−1)/4)·((h − v + 2iv)/p) at p ≡ 13 mod 24 at {c['b']} of the {c['odd']} odd; without the quadratic "
          f"symbols (control) at {c['bi']}")
    print(f"(27) M′_p ≡ 2 mod 4 ⇔ (2/p)₄·((h + |v|)/p)₄·(2/|h − |v||) = −1 at p ≡ 1 mod 24 and "
          f"((h + |v|)/p)₄·(−1/(|v|/2)) = −1 at p ≡ 13 mod 24, at {c['t']} of the {c['lvl']} with (3/p)₄ = 1; "
          f"without (2/p)₄ (control) at {c['c1']} of {c['n1']}; without (−1/(|v|/2)) (control) at {c['c13']} of "
          f"{c['n13']}")
    print(f"(27) its first or third line certifies L(E^(−2p), 1) ≠ 0 at {c['cert']} of {c['rows']}; M′_p ≠ 0 at "
          f"{c['nz']} of them")


if __name__ == "__main__":
    main()
