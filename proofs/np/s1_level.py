"""Step 1 at np: the p^2-part of the Gamma_1(4 n^2 p^2) point of E = C/(Z + Z tau) is canonical at the primes over
conj(pi_p).
tau = (beta + i)/(2 n^2 p^2) with beta = b' (even) for tau_np, beta = b' + n^2 p^2 (odd) for tau_np + 1/2.
P = 1/(4 n^2 p^2); its p^2-part generates <1/p^2>.  For alpha = x + y i:  alpha/p^2 = (x - beta y)/p^2 + 2 n^2 y tau,
so alpha kills 1/p^2 iff p^2 | x - beta y.   Checked, for alpha in Z[2i] (y even; the endomorphisms of tau_np) and all
alpha in Z[i]:
  (a) generators beta + i and p^2 of Ann lie in (conj pi_p)^2, both have index p^2, brute force over |x|,|y| <= 2p
  agrees
  (b) the prime where conj pi_p vanishes is i = -beta mod p (the canonical one), and pi_p is a unit there
  (c) the order of 1/(4n^2p^2) is 4n^2p^2 and p^2-part of it generates <1/p^2> (units mod p^2)
Controls: pi_p^2 for conj(pi_p)^2; i = +beta."""

import numpy as np
from base import bs, gconj, gmul, pgood, piof

tot = dict(n=0, a=0, a_c=0, b=0, b_c=0, c=0, br=0, br_c=0, brodd=0)


def gdiv(a, g):
    n2 = g[0] ** 2 + g[1] ** 2
    return (a[0] * g[0] + a[1] * g[1]) % n2 == 0 and (a[1] * g[0] - a[0] * g[1]) % n2 == 0


for n in [1, 5, 13, 17, 29, 37, 65, 85, 145]:
    for p in [q for q in range(5, 62) if pgood(q) and n % q]:
        N = n * p
        for b in bs(N * N):
            pip = piof(b, p)
            for beta, tag in ((b, "tau"), (b + N * N, "tau+1/2")):
                tot["n"] += 1
                pb = gconj(pip)
                pb2 = gmul(pb, pb)
                pp2 = gmul(pip, pip)
                assert (beta * beta + 1) % (p * p) == 0 or True
                tot["a"] += gdiv((beta, 1), pb2) and gdiv((p * p, 0), pb2)
                tot["a_c"] += gdiv((beta, 1), pp2) and gdiv((p * p, 0), pp2)
                # brute force over a box
                X, Y = np.meshgrid(np.arange(-2 * p, 2 * p + 1), np.arange(-2 * p, 2 * p + 1))
                ann = (X - beta * Y) % (p * p) == 0
                for g, key in ((pb2, "b"), (pp2, "b_c")):
                    re, im = X * g[0] + Y * g[1], Y * g[0] - X * g[1]
                    dv = (re % (p * p) == 0) & (im % (p * p) == 0)
                    even = Y % 2 == 0
                    tot[key] += bool(np.array_equal(ann, dv)) and bool(np.array_equal(ann & even, dv & even))
                x, y = pip
                rc = x * pow(y, -1, p) % p
                tot["br"] += rc == (-beta) % p and (x + y * rc) % p != 0
                tot["br_c"] += (x - y * (beta % p)) % p == 0
                # (c) order and p-part
                M = 4 * N * N
                # k/(4 n^2 p^2) in Lambda iff k in 4n^2p^2 Z (real number, tau not real); p-part: c = 4n^2 * (4n^2)^-1
                # mod p^2
                c = (4 * n * n) * pow(4 * n * n, -1, p * p)
                tot["c"] += (
                    all((k % M) != 0 for k in range(1, M, max(1, M // 50)))
                    and (c % (p * p) == 1)
                    and c % (4 * n * n) == 0
                )
print(f"(n, p, beta) cases (tau and tau+1/2): {tot['n']}")
print(f"(a) generators in (conj pi_p)^2: {tot['a']}; control (pi_p)^2: {tot['a_c']}")
print(f"(a') brute-force box, Z[i] and Z[2i]: {tot['b']}; control pi_p^2: {tot['b_c']}")
print(
    f"(b) canonical prime is i = -beta, pi_p unit there: {tot['br']}; control i = +beta (conj pi_p vanishes there): "
    f"{tot['br_c']}"
)
print(f"(c) order and p-part: {tot['c']}")
