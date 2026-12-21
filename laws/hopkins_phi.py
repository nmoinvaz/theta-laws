"""Law 218: the moduli of Hopkins's terms are the function φ_d of (204).

At d = 11, 19, 43, 67 and 163, each class Q of discriminant −p gives the hermitian lattice Λ_Q of (213), and by
(215) |θ_Q(τ)| = c p^¼ |η(z_d)|² with c a constant of the class of Λ_Q. Each class of Λ_Q is Hom(E, E_j) for
E: y² = x³ − x over F_(d²) and a supersingular j, with the degree as its norm, and

    (218) c(Λ_Q) = φ_d(j)

with φ_d the function of (204) on the supersingular j mod d, read off the theta sums of (202).

The script labels each Λ_Q at the primes below --max by its number of vectors of each norm up to 40, as in (215).
At the primes n ≤ 37 other than d, that number at n must be |Aut(E_j)| times the multiplicity of j as a root of
Φ_n(1728, Y) mod d, and it checks that exactly one Frobenius orbit of supersingular j fits each label, and that φ_d
there is c.

Control: the other j in F_d in place of 1728 as the base of Φ_n.

usage: uv run --with numpy --with cypari2 python laws/hopkins_phi.py [--max 1500] [--jobs 8]
"""

import argparse
import multiprocessing
from collections import defaultdict

from common import isprime, legendre
import hopkins_gross

PHI = {                                                                  # d: [(φ_d, [coefficients of the orbit])]
    11: [(0, [1, -1728]), (2, [1, 0])],
    19: [(0, [1, -1728]), (2, [1, -7])],
    43: [(0, [1, -1728]), (2, [1, 19, 16]), (4, [1, -41])],
    67: [(0, [1, -1728]), (2, [1, 8, 45]), (4, [1, 44, 24]), (6, [1, -66])],
    163: [(0, [1, -1728]), (2, [1, 72, 61]), (4, [1, 152, 110]), (8, [1, 70, 135]), (10, [1, 125, 27]),
          (12, [1, 119, 21]), (14, [1, 24, 78]), (20, [1, -127])],
}
NS = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
NORMS = 40


def aut(d, poly):
    if len(poly) == 3:
        return 2
    j = -poly[1] % d
    return 4 if j == 1728 % d else 6 if j == 0 else 2


def predicted(pari, d, base):
    """for each orbit of PHI[d], the vector |Aut(E_j)| · mult_j Φ_n(base, Y) mod d over NS"""
    out = []
    for _, poly in PHI[d]:
        g = pari(f"Mod(1, {d}) * Pol({[c % d for c in poly]}, 'y)")
        row = []
        for n in NS:
            if n == d:
                row.append(None)
                continue
            P = pari(f"subst(lift(polmodular({n}, 0, Mod({base}, {d}))), x, y) * Mod(1, {d})")
            m = 0
            while pari("(P, g) -> P % g == 0")(P, g):
                P = pari("(P, g) -> P \\ g")(P, g)
                m += 1
            row.append(aut(d, poly) * m)
        out.append(row)
    return out


def job(args):
    hopkins_gross.NORMS = NORMS
    return hopkins_gross.job(args)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1500)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    tasks = [(d, p, False) for d in PHI for p in range(5, args.max)
             if isprime(p) and p % 4 == 3 and p != d and legendre(-d, p) == 1]
    labels = defaultdict(set)
    with multiprocessing.Pool(args.jobs) as pool:
        for d, p, z, r, r0, out in pool.imap_unordered(job, tasks):
            for lab, v, _ in out:
                labels[(d, lab)].add(v)
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(10**9, silent=True)
    print(f"# primes p ≡ 3 mod 4 below {args.max:,} split in Q(√−d); labels of Λ_Q by their norms 1–40")
    for d in PHI:
        labs = {lab: vs for (dd, lab), vs in labels.items() if dd == d}
        pred = predicted(pari, d, 1728)
        other = next(-poly[1] % d for _, poly in PHI[d] if len(poly) == 2 and -poly[1] % d != 1728 % d)
        ctl = predicted(pari, d, other)
        one = good = cgood = 0
        for lab, vs in labs.items():
            obs = [lab[n - 1] if n != d else None for n in NS]
            fits = [i for i, row in enumerate(pred) if row == obs]
            cfits = [i for i, row in enumerate(ctl) if row == obs]
            one += len(fits) == 1
            good += len(fits) == 1 and len(vs) == 1 and PHI[d][fits[0]][0] == round(min(vs))
            cgood += len(cfits) == 1 and len(vs) == 1 and PHI[d][cfits[0]][0] == round(min(vs))
        print(f"(218) d = {d}: {len(labs)} labels, {len(PHI[d])} orbits of supersingular j; one orbit fits at {one}, "
              f"and c = φ_d there at {good}; with base j = {other} (control) at {cgood}")


if __name__ == "__main__":
    main()
