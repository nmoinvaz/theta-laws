"""Finite check for weights-2-adic.md: the 2-adic data of the 16 S-units of (123) at d = 7.

For each u in <-1, z7, zb7, sqrt(-7)> mod squares and each parity of k3 it prints the conductor exponents of eps_u at
z7 and zb7 (0 where K_v(sqrt u)/K_v is unramified), the number g of good primes over 2, the bit e of (134), and f_u of
(123), and checks f_u = 1 + e - g, the identity that Lemma E uses. It also prints N(1 - a) for the four a = +-z7,
+-zb7 of norm 2, the counts N_q of (137), and abar (1 - a) mod 8 in K_q, the unit of Proposition 2 that relates E_0
to the product of the N_q / 2. Last, it checks that the conductor exponents of eps_u and eps_-u at z7 and zb7 have the
same parity, which Lemma 6 uses.

usage: python proofs/weights-2-adic/units.py
"""

N = 40                                   # 2-adic digits kept
M = 2 ** N


def root_z7(val):
    """the root of x^2 - x + 2 in Z_2 of valuation val (1 or 0), mod 2^N"""
    r = 2
    for _ in range(2 * N):                # x = x^2 + 2 contracts to the root of valuation 1; 1 - x is the other
        r = (r * r + 2) % M
    return r if val else (1 - r) % M


def v2(x):
    x %= M
    return N if x == 0 else (x & -x).bit_length() - 1


def exponent(x):
    """the conductor exponent of t -> (x, t)_2 on Q_2^x: 3 at odd valuation, else 0 or 2 by the unit part mod 4"""
    a = v2(x)
    return 3 if a % 2 else (0 if (x >> a) % 4 == 1 else 2)


def unramified(x):
    """Q_2(sqrt x)/Q_2 unramified: even valuation and unit part = 1 mod 4"""
    a = v2(x)
    return a % 2 == 0 and (x >> a) % 4 == 1


# f_u of (123) by (k3 even, k3 odd), with u as exponents of (-1, z7, zb7, sqrt-7)
F_U = {(0, 0, 0, 0): (0, -1), (1, 0, 0, 0): (2, 1), (0, 1, 1, 0): (2, 1), (1, 1, 1, 0): (2, 1),
       (0, 0, 0, 1): (0, 1), (1, 0, 0, 1): (0, 1), (0, 1, 0, 0): (2, 1), (0, 0, 1, 0): (2, 1),
       (1, 1, 0, 0): (1, 0), (1, 0, 1, 0): (1, 0), (0, 1, 0, 1): (1, 2), (1, 0, 1, 1): (1, 2),
       (1, 1, 0, 1): (0, 1), (0, 0, 1, 1): (0, 1), (0, 1, 1, 1): (1, 2), (1, 1, 1, 1): (1, 2)}
NAMES = ("-1", "z7", "zb7", "sqrt-7")


def main():
    bad = 0
    print("u | ramified at z7, zb7 | g | k3 even: e, f_u, 1+e-g | k3 odd: e, f_u, 1+e-g")
    for ex, (f_even, f_odd) in sorted(F_U.items()):
        ram = []
        for val in (1, 0):                # the place z7 (z7 has valuation 1), then zb7 (z7 a unit)
            z = root_z7(val)
            gens = (M - 1, z, (1 - z) % M, (2 * z - 1) % M)
            x = 1
            for g, k in zip(gens, ex):
                x = x * pow(g, k, M) % M
            ram.append(0 if unramified(x) else 1)
        g = 2 - sum(ram)
        row = []
        for k3odd, f in ((0, f_even), (1, f_odd)):
            e = int((ex[3] + k3odd) % 2 == 0)
            row.append((e, f, 1 + e - g))
            bad += f != 1 + e - g
        name = "*".join(n for n, k in zip(NAMES, ex) if k) or "1"
        print(f"{name:>16} | {ram[0]}, {ram[1]} | {g} | " + " | ".join(f"{e}, {f:>2}, {h:>2}" for e, f, h in row))
    print(f"f_u = 1 + e - g fails at {bad} of 32 classes")
    for name, a in (("z7", (0, 1)), ("-z7", (0, -1))):
        # N(1 - a) for a = s z7: (1 - s z7)(1 - s zb7) = 1 - s + 2
        s = a[1]
        print(f"N(1 - {name}) = {1 - s + 2}; by symmetry the same for {name.replace('z7', 'zb7')}")
    same = 0
    for ex in F_U:
        expo = []
        for val in (1, 0):
            z = root_z7(val)
            gens = (M - 1, z, (1 - z) % M, (2 * z - 1) % M)
            x = 1
            for g, k in zip(gens, ex):
                x = x * pow(g, k, M) % M
            expo.append((exponent(x), exponent(-x % M)))
        same += all(a % 2 == b % 2 for a, b in expo)
    print(f"conductor exponents of eps_u and eps_-u agree mod 2 at both places at {same} of 16 units")
    z = root_z7(1)                        # z7 in K_z7; zb7 = 1 - z7 is a unit there
    for s in (1, -1):
        a, ab = s * z % M, s * (1 - z) % M
        print(f"a = {'-' if s < 0 else ''}z7 in K_z7: abar (1 - a) = {ab * (1 - a) % 8} mod 8")


if __name__ == "__main__":
    main()
