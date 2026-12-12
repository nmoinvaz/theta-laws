"""The ε of (21) is the quadratic residue symbol ((1 + 2ω)/π̄_1)_2, that is (s3'/p) with s3' ≡ √−3 mod π̄_1.

By the product formula, ((1 + 2ω)/π̄_1)_2 = (1 + 2ω, π̄_1)_2 · (1 + 2ω, π̄_1)_(√−3), and the second factor is
(π̄_1 mod √−3 / 3) = 1 as π̄_1 ≡ 1 mod 3. At the unramified prime 2, (1 + 2ω, u)_2 for a unit u depends only on
u mod 4, since K_2(√(1 + 4c)) is unramified and so units are norms from it. So it is a table over (Z[ω]/4)^×:
    (T) (1 + 2ω, u)_2 = ε(ū) for the 12 classes u, each at 3 representatives, by PARI's nfhilbert;
    (P) the classes ±{ω^k, ω^k (1 + 2ω)} partition (Z[ω]/4)^×, so the ε of (21) is well defined;
    (E) end to end at the primes p ≡ 1 mod 9 below pmax: ε = ((1 + 2ω)/π̄_1)_2 = (s3'/p). Control: (s3/p).
usage: python epsilon.py [pmax], default 6000
"""

import os
import sys

import cypari2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import isprime  # noqa: E402
from hexagon import mul, primary  # noqa: E402

pari = cypari2.Pari()
nf = pari("nfinit(y^2 + y + 1)")
pr2 = pari.idealprimedec(nf, 2)[0]
LAM = pari("Mod(1 + 2*y, y^2 + y + 1)")


def red(u):
    return (u[0] % 4, u[1] % 4)


def eps_of(pi):
    """ε = ±1 with ε π ≡ ω^k or ω^k (1 + 2ω) mod 4"""
    gens = set()
    for k in range(3):
        wk = (1, 0)
        for _ in range(k):
            wk = mul(wk, (0, 1))
        gens |= {red(wk), red(mul(wk, (1, 2)))}
    if red(pi) in gens:
        return 1
    if red((-pi[0], -pi[1])) in gens:
        return -1
    return None


def elt(u):
    return pari(f"Mod({u[0]} + {u[1]}*y, y^2 + y + 1)")


def main(pmax):
    units = [(a, b) for a in range(4) for b in range(4) if (a % 2, b % 2) != (0, 0)]
    signs = {u: eps_of(u) for u in units}
    part = all(v is not None for v in signs.values()) and sum(v == 1 for v in signs.values()) == 6
    ok = 0
    for u in units:
        conj = (u[0] - u[1], -u[1])  # conj(a + bω) = (a − b) − bω
        reps = [(u[0] + 4 * c, u[1] + 4 * e) for c, e in ((0, 0), (1, 3), (5, 2))]
        vals = {int(pari.nfhilbert(nf, LAM, elt(v), pr2)) for v in reps}
        ok += len(vals) == 1 and vals.pop() == eps_of(conj)
    print(f"(P) ±{{ω^k, ω^k(1 + 2ω)}} partition the 12 units mod 4: {part}")
    print(f"(T) (1 + 2ω, u)_2 = ε(ū), constant on each class: {ok} of {len(units)}")
    n = e_ok = e_ctl = 0
    for q in (q for q in range(19, pmax, 18) if isprime(q)):  # odd p ≡ 1 mod 9 is p ≡ 1 mod 18
        a, b = primary(q)
        c, d = -a, -b  # π_1 = c + dω
        assert (c - 1) % 3 == 0 and d % 3 == 0
        pib = (c - d, -d)  # π̄_1
        w = next(x for x in range(q) if (x * x + x + 1) % q == 0 and (c + d * x) % q == 0)  # ω mod π_1
        s3 = (2 * w + 1) % q
        leg = int(pari.kronecker(-s3 % q, q))
        sym = int(pari.nfhilbert(nf, LAM, elt(pib), pari.idealfactor(nf, elt(pib))[0][0]))
        n += 1
        e_ok += eps_of((c, d)) == leg == sym
        e_ctl += eps_of((c, d)) == int(pari.kronecker(s3, q))
    print(
        f"(E) ε = ((1 + 2ω)/π̄_1)_2 = (s3'/p) at the primes p ≡ 1 mod 9 below {pmax}: {e_ok} of {n}; "
        f"control (s3/p): {e_ctl} of {n}"
    )


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6000)
