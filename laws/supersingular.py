"""
Law (204): at d = 11, 19, 43, 67, 163 and a prime p split in Q(√−d), the absolute values of the integer
function e of (202) are the values of one function φ_d on the supersingular j-invariants mod d, taken at the
p + 1 curves p-isogenous to j = 1728:

    {|e_g| : g ∈ (Z/p)^×} ∪ {0, 0} = {φ_d(j) : Φ_p(1728, j) ≡ 0 mod d}

as multisets, the roots j in F_(d²) counted with multiplicity. φ_d is fitted from the counts of each value,
then the equality is checked at every prime below TOP_P. Control: the same fit from the other supersingular
j in F_d, at d = 43, 67 and 163; with two classes, at d = 11 and 19, every base fits.

Run by theta_orbits.py.
"""

import numpy as np

TOP_P = 300

GP = (
    "ss204(d) = my(a = ffgen(d^2, 'a), g = ffprimroot(a), s = List()); "
    "if(ellissupersingular(0 * a), listput(s, 0 * a)); "
    "for(k = 0, d^2 - 2, my(x = g^k); if(ellissupersingular(x), listput(s, x))); [a^0, Vec(s)]",
    "row204(d, p, j0, one, s) = my(P = polmodular(p, 0, Mod(j0, d)), "
    "f = factor(Pol(apply(c -> lift(c) * one, Vec(P)))), m = vector(#s)); "
    "for(r = 1, #f~, my(z = -polcoef(f[r, 1], 0)); for(k = 1, #s, if(s[k] == z, m[k] += f[r, 2]))); m",
)


def fit(rows, counts, vals):
    """the 0/1 map from classes to values with counts[v][i] + 2·[v = 0] = Σ_j map[v][j]·rows[i][j], or None"""
    a = np.column_stack([np.array(rows, dtype=float), np.ones(len(rows))])
    out = {}
    for v in vals:
        n = np.array(counts[v], dtype=float)
        sol = np.linalg.lstsq(a, n, rcond=None)[0]
        pick = np.round(sol[:-1]).astype(int)
        if not np.all(np.isin(pick, (0, 1))) or round(sol[-1]) != (-2 if v == 0 else 0):
            return None
        out[v] = pick
    return out


def check(job):
    """the lines on (204) at one d, from data mapping each prime p to the list of e over (Z/p)^×"""
    import cypari2

    d, data = job
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    for f in GP:
        pari(f)
    one, ss = pari(f"ss204({d})")
    row204 = pari("row204")
    prod = pari("(v, s) -> my(P = 1); for(k = 1, #v, P *= (x - s[v[k]])); P")
    names = [str(x) for x in ss]
    rational = [i for i, x in enumerate(ss) if int(pari("(x) -> poldegree(x.pol) <= 0")(x))]
    ps = sorted(p for p in data if p < TOP_P)
    vals = sorted({abs(x) for p in ps for x in data[p]} | {0})
    counts = {v: [sum(1 for x in data[p] if abs(x) == v) for p in ps] for v in vals}
    lines = []
    lift = pari("(x) -> lift(polcoef(x.pol, 0))")
    for j0 in sorted((int(lift(ss[i])) for i in rational), key=lambda j: j != 1728 % d):
        if j0 != 1728 % d and len(names) == 2:
            continue
        rows = [[int(x) for x in row204(d, p, j0, one, ss)] for p in ps]
        phi = fit(rows, counts, vals)
        if j0 != 1728 % d:
            lines.append(f"  control, j0 = {j0}: {'fits' if phi else 'no fit'}")
            continue
        if phi is None:
            lines.append(f"d = {d}: (204) no fit from j0 = 1728 at {len(ps)} primes")
            continue
        val_of = {j: v for v, pick in phi.items() for j in range(len(names)) if pick[j]}
        good = sum(sorted([abs(x) for x in data[p]] + [0, 0]) ==
                   sorted(val_of.get(j, -1) for j in range(len(names)) for _ in range(row[j]))
                   for p, row in zip(ps, rows))
        polys = "; ".join(f"{v} at the roots of {prod([j + 1 for j in range(len(names)) if phi[v][j]], ss)}"
                          for v in vals)
        lines.append(f"d = {d}: (204) multisets equal at {good} of {len(ps)} primes below {TOP_P}, from j0 = 1728 ≡ "
                     f"{1728 % d}, {len(names)} supersingular j; φ_d: {polys}")
    return lines
