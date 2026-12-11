"""Gross-Koblitz at p = 1 mod 3, mod p^2: Gamma_p(2/3)^3 * rho^e is a root of unity, i.e. (.)^(p-1) = 1 mod p^2.
rho = a + b*w~ with N(a + b w) = p, w~ a primitive cube root of 1 mod p^2 with rho != 0 mod p (unit root of Frobenius).
Hence log_p Gamma_p(2/3)^3 = -log_p rho. As 1/(p-1) = -1 mod p, that is +(1/3) log_p rho^(p-1): Gamma_p(2/3)
carries (rho^(p-1))^(1/3). Controls: rho^(-1) for rho, no rho, and the square of Gamma_p."""

from sympy import isprime


def gamma_p(N, p, mod):
    """Gamma_p(x) mod p^2 for x = N mod p^2, 0 < N < p^2: (-1)^N prod_{0<j<N, p not | j} j"""
    r = 1
    for j in range(1, N):
        if j % p:
            r = r * j % mod
    return (-1) ** N * r % mod


res = {"e=+1": [0, 0], "e=-1": [0, 0], "Gamma^3 alone": [0, 0], "Gamma^2 rho": [0, 0]}
for p in range(7, 460):
    if not isprime(p) or p % 3 != 1:
        continue
    mod = p * p
    N = (2 * pow(3, -1, mod)) % mod
    G = gamma_p(N, p, mod)
    # norm p element: a^2 - a b + b^2 = p
    ab = None
    for b in range(0, int(p**0.5 * 1.2) + 2):
        for a in range(-2 * int(p**0.5) - 2, 2 * int(p**0.5) + 3):
            if a * a - a * b + b * b == p:
                ab = (a, b)
                break
        if ab:
            break
    a, b = ab
    roots = [w for w in range(2, mod) if pow(w, 3, mod) == 1 and w != 1]
    rho = None
    for w in roots:
        v = (a + b * w) % mod
        if v % p:
            rho = v

    def z(e):
        return (pow(G, 3, mod) * pow(rho, e, mod)) % mod

    def ok(x):
        return pow(x, p - 1, mod) == 1

    res["e=+1"][0] += ok(z(1))
    res["e=-1"][0] += ok(z(-1))
    res["Gamma^3 alone"][0] += ok(pow(G, 3, mod))
    res["Gamma^2 rho"][0] += ok(pow(G, 2, mod) * rho % mod)
    for k in res:
        res[k][1] += 1
for k, (a_, n) in res.items():
    print(f"{k}: {a_}/{n}")
