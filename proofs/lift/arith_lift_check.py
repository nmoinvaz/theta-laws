"""Exactness of the constants in the mod p^2 lift of (5) and (6) (steps (d) of the proofs).
(5): 2^(pm) * eta_p = (-1)^(m/2) mod p^2, p = 1 mod 8, eta_p = (-1)^m ((1+r)/p), r = -b mod p.
(6): C2 = (2/p) 2^(pm) eta_p (-2/pi)_4^(-1) (-i)^(-mp) = 8^(pm) mod p^2, p = 1 mod 4, with i -> r~ = -b mod p^2
     and (-2/pi)_4 = i^j, i^j = (-2)^m mod pi where i = b mod pi.
C2 = C1^p with C1 = (2/p) 2^m i^m eta_p (-2/pi)_4^(-1) (p = 1 mod 4 so i^p = i)."""

from sympy import isprime, sqrt_mod, legendre_symbol as leg


def run():
    n5 = c5 = n6 = c6a = c6b = c6c = 0
    ntot5 = ntot6 = 0
    for p in range(5, 700):
        if not isprime(p) or p % 4 != 1:
            continue
        m = (p - 1) // 4
        mod = p * p
        b = [x for x in sqrt_mod(-1 % mod, mod, all_roots=True) if x % 2 == 0]
        b = b[0] if b else sqrt_mod(-1 % mod, mod, all_roots=True)[0]
        rt = (-b) % mod  # i -> r~ at the prime P over pi-bar
        r = rt % p
        eta = (-1) ** m * leg((1 + r) % p, p)
        # quartic symbol (-2/pi)_4 = i^j, i = b mod pi
        j = next(jj for jj in range(4) if pow(b, jj, p) == pow(-2, m, p))
        two_p = leg(2, p)
        C2 = two_p * pow(2, p * m, mod) * eta * pow(rt, -j, mod) * pow(rt, m * p, mod) % mod  # (-i)^(-mp) = i^(mp)
        tgt = pow(8, p * m, mod)
        ntot6 += 1
        n6 += (C2 - tgt) % mod == 0
        c6a += (-C2 - tgt) % mod == 0  # sign flip of eta
        c6b += (
            two_p * pow(2, p * m, mod) * eta * pow(rt, -j, mod) * pow(rt, m, mod) * (1 if two_p == 1 else 1) * 2 - tgt
        ) % mod == 0  # wrong constant (factor 2)
        c6c += (C2 * pow(2, -p * m, mod) * pow(2, m, mod) - tgt) % mod == 0  # 2^m for 2^(pm)
        if p % 8 == 1:
            ntot5 += 1
            n5 += (pow(2, p * m, mod) * eta - (-1) ** (m // 2)) % mod == 0
            c5 += (pow(2, m, mod) * eta - (-1) ** (m // 2)) % mod == 0
    print(
        f"(5) 2^(pm) eta_p = (-1)^(m/2) mod p^2: {n5}/{ntot5} primes p = 1 mod 8 below 700; control 2^m for 2^(pm): "
        f"{c5}/{ntot5}"
    )
    print(
        f"(6) C2 = 8^(pm) mod p^2: {n6}/{ntot6} primes p = 1 mod 4 below 700; controls: -eta {c6a}, extra factor 2 "
        f"{c6b}, 2^m for 2^(pm) {c6c}"
    )


run()
