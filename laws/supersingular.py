"""
Law (204): at d = 11, 19, 43, 67, 163 and a prime p split in Q(√−d), the absolute values of the integer
function e of (202) are the values of one function φ_d on the supersingular j-invariants mod d, taken at the
p + 1 curves p-isogenous to j = 1728:

    {|e_g| : g ∈ (Z/p)^×} ∪ {0, 0} = {φ_d(j) : Φ_p(1728, j) ≡ 0 mod d}

as multisets, the roots j in F_(d²) counted with multiplicity. φ_d is fitted from the counts of each value,
then the equality is checked at every prime below TOP_P. Control: the same fit from the other supersingular
j in F_d, at d = 43, 67 and 163; with two classes, at d = 11 and 19, every base fits.

Law (207) gives e itself. Let E be y² = x³ − x over F_(d²), ω = dx/2y, √−d acting as the Frobenius x ↦ x^d and i as
(x, y) ↦ (−x, ι·y). For λ of norm p, let ℓ_g = (1 + g·i)·ker λ in E[p], and E_g = E/ℓ_g with the differential ω_g
that the quotient map pulls back to ω (Vélu's model y² = x³ + Ax + B, E_4 = −48A, E_6 = 864B). With k = (d + 1)/2:

    (207) λ·e_g ≡ C_d·E_k(E_g, ω_g) mod (√−d) at the inert d,
          λ·(e_g − e_1) ≡ −(E_4(E_g, ω_g) − E_4(E, λ⁻¹·ω)) mod (√−7) at d = 7

with C_d in ι·F_d, one constant at each d. E_k is the Eisenstein series, ≡ θ of O_K mod d. Checked at every g, b
and prime below TOP_P; |e_g| is then a function of j(E_g), (204) pointwise. Controls: λ dropped; e_2g for e_g; a
base line other than ker λ.

Run by theta_orbits.py.
"""

import itertools
import math
from collections import Counter, defaultdict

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


GP207 = (
    "pt207(E, m, p) = my(R); while(1, R = ellmul(E, random(E), m); if(R != [0], "
    "while(ellmul(E, R, p) != [0], R = ellmul(E, R, p)); return(R)))",
    "lin207(E, P1, P2, tab, p, R) = [mapget(tab, ellweilpairing(E, R, P2, p)), "
    "mapget(tab, ellweilpairing(E, P1, R, p))]~",
    "eis207(k) = my(N = k + 2, E4 = 1 + 240 * sum(n = 1, N, sigma(n, 3) * 'q^n) + O('q^(N + 1)), "
    "E6 = 1 - 504 * sum(n = 1, N, sigma(n, 5) * 'q^n) + O('q^(N + 1)), "
    "Ek = 1 - 2 * k / bernfrac(k) * sum(n = 1, N, sigma(n, k - 1) * 'q^n) + O('q^(N + 1)), "
    "ms = select(v -> 4 * v[1] + 6 * v[2] == k, concat(vector(k \\ 4 + 1, a, vector(k \\ 6 + 1, b, [a - 1, b - 1])))), "
    "M = matrix(N + 1, #ms, n, i, polcoef(E4^ms[i][1] * E6^ms[i][2], n - 1)), "
    "c = matsolve(M[1..#ms, ], vector(#ms, n, polcoef(Ek, n - 1))~)); "
    "if(M * c != vector(N + 1, n, polcoef(Ek, n - 1))~, error(\"basis\")); [ms, c]",
    "models207(d, ps, lams, base, ek, full) = my(k = lcm(apply(p -> znorder(Mod(-d, p)), ps)), a = ffgen(d^(2 * k), "
    "'a), E = ellinit([0, 0, 0, -1, 0], a), io = sqrt(-a^0), m = abs((-d)^k - 1), n = vecprod(ps), per = "
    "vector(#ps), im, fr, ab, val, out = vector(#lams)); im = (R -> [-R[1], io * R[2]]); fr = (R -> [R[1]^d, "
    "R[2]^d]); ab = (z -> [lift(polcoef(((z + z^d) / 2).pol, 0)), lift(polcoef(((z - z^d) / (2 * io)).pol, 0))]); "
    "val = (F -> sum(r = 1, #ek[1], ek[2][r] * (-48 * F[4])^ek[1][r][1] * (864 * F[5])^ek[1][r][2])); for(s = 1, "
    "#ps, my(p = ps[s], cof = m / p^valuation(m, p), P1 = pt207(E, cof, p), P2, w = a^0, tab = Map()); while(w == "
    "a^0, P2 = pt207(E, cof, p); w = ellweilpairing(E, P1, P2, p)); for(j = 0, p - 1, mapput(tab, w^j, j)); per[s] "
    "= [P1, P2, matconcat([lin207(E, P1, P2, tab, p, im(P1)), lin207(E, P1, P2, tab, p, im(P2))]) * Mod(1, p), "
    "matconcat([lin207(E, P1, P2, tab, p, fr(P1)), lin207(E, P1, P2, tab, p, fr(P2))]) * Mod(1, p)]); for(r = 1, "
    "#lams, my(v0 = vector(#ps, s, if(base, [1, 0]~ * Mod(1, ps[s]), matker((lams[r][1] * matid(2) + lams[r][2] * "
    "per[s][4]) / 2)[, 1])), row = if(full, List(), vector(n - 1)), at); at = (v -> my(G = [0], F); for(s = 1, #ps, "
    "my(vv = if(v[s] == ps[s], per[s][3] * v0[s], (matid(2) + v[s] * per[s][3]) * v0[s])); G = elladd(E, G, "
    "elladd(E, ellmul(E, per[s][1], lift(vv[1])), ellmul(E, per[s][2], lift(vv[2]))))); F = ellisogeny(E, G, 1); "
    "[ab(val(F) * a^0), ab(ellinit(F).j)]); if(full, forvec(v = vector(#ps, s, [0, ps[s]]), listput(row, at(v))), "
    "for(g = 1, n - 1, if(gcd(g, n) == 1, row[g] = at(vector(#ps, s, g % ps[s]))))); out[r] = Vec(row)); "
    "[ab(val([0, 0, 0, -1, 0]) * a^0), out]",
)


def gmul(x, y, d):
    return ((x[0] * y[0] - x[1] * y[1]) % d, (x[0] * y[1] + x[1] * y[0]) % d)


def gdiv(x, y, d):
    n = pow((y[0] * y[0] + y[1] * y[1]) % d, -1, d)
    return gmul(x, ((y[0] * n) % d, (-y[1] * n) % d), d)


def ratios(scale, top, e, models, ps, d, shift=1):
    """the set of scale·e_(shift·g) over E_k(E_g) − top at a prime, or over Σ_S (−1)^|S|·E_k(E_(g_S)) at n with two
    primes or more, g_S having coordinate 1 at the primes in S; in F_d[ι], with "≠" where one side alone vanishes"""
    n = len(e) + 1
    subs = [[q for i, q in enumerate(ps) if m >> i & 1] for m in range(1 << len(ps))] if len(ps) > 1 else [[]]
    out = set()
    for g in range(1, n):
        if math.gcd(g, n) != 1:
            continue
        num = (scale * e[g * shift % n - 1] % d, 0)
        den = [-top[0] % d, -top[1] % d] if len(ps) == 1 else [0, 0]
        for sub in subs:
            h = g
            for q in sub:
                h = h + (1 - h) * (n // q) * pow(n // q, -1, q) % n
            sign = (-1) ** len(sub)
            den = [(den[0] + sign * models[h % n - 1][0][0]) % d, (den[1] + sign * models[h % n - 1][0][1]) % d]
        den = tuple(den)
        if num == (0, 0) or den == (0, 0):
            if num != den:
                out.add("≠")
            continue
        out.add(gdiv(num, den, d))
    return out


def point(ps, xs):
    """the index of the point (x_p) of ∏ P¹(F_p), x_p = p at ∞, in the order of cyclotomic.lattices"""
    i = 0
    for p, x in zip(ps, xs):
        i = i * (p + 1) + x
    return i


def lattice_ratios(scale, f, models, ps, d, shift=1):
    """the set of scale·f(shift·L) over E_k(E/ℓ_L) − E_k(E/ℓ_0) at the lattices L of P¹(Z/n), in F_d[ι], with "≠"
    where one side alone vanishes; f is e(L) − e(L_0) in the order of cyclotomic.lattices"""
    out = set()
    for xs in itertools.product(*[range(p + 1) for p in ps]):
        num = (scale * f[point(ps, [x if x == p else x * shift % p for p, x in zip(ps, xs)])] % d, 0)
        m, m0 = models[point(ps, xs)][0], models[0][0]
        den = ((m[0] - m0[0]) % d, (m[1] - m0[1]) % d)
        if num == (0, 0) or den == (0, 0):
            if num != den:
                out.add("≠")
            continue
        out.add(gdiv(num, den, d))
    return out


def models(job):
    """(207) at one d and squarefree n = Π ps: for each (u, t, e, f) of λ, the ratios of the law and its controls,
    over the units and over every lattice, and at a prime the pairs (j(E_g), |e_g|); e is indexed by g, e[g − 1] at
    g = 1, ..., n − 1, and f by the lattices of P¹(Z/n)"""
    import cypari2

    d, ps, cases = job
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9, silent=True)
    for f in GP207:
        pari(f)
    pari.setrand(1)
    k = (d + 1) // 2
    lams = [[2 * u, 2 * t] if d == 7 else [u, t] for u, t, _, _ in cases]
    try:
        ek0, full = pari(f"models207({d}, {list(ps)}, {lams}, 0, eis207({k}), 1)")
        _, ctl = pari(f"models207({d}, {list(ps)}, {lams}, 1, eis207({k}), 0)")
    except cypari2.PariError as ex:
        raise RuntimeError(f"{d} {ps}: {ex}") from None

    def conv(row):
        return [((int(m[0][0]), int(m[0][1])), (int(m[1][0]), int(m[1][1]))) if len(m) else None for m in row]

    ek0 = (int(ek0[0]), int(ek0[1]))
    out = []
    n = math.prod(ps)
    for (u, t, e, f), frow, crow in zip(cases, full, ctl):
        frow, crow = conv(frow), conv(crow)
        row = [frow[point(ps, [g % p for p in ps])] if math.gcd(g, n) == 1 else None for g in range(1, n)]
        lam = u % d if d == 7 else u * pow(2, -1, d) % d
        top = gmul((pow(lam, k, d), 0), ek0, d)
        out.append(dict(law=ratios(lam, top, e, row, ps, d), bare=ratios(1, top, e, row, ps, d),
                        double=ratios(lam, top, e, row, ps, d, 2), base=ratios(lam, top, e, crow, ps, d),
                        lattice=lattice_ratios(lam, f, frow, ps, d) if f else None,
                        lattice2=lattice_ratios(lam, f, frow, ps, d, 2) if f else None,
                        js=[(m[1], abs(x)) for m, x in zip(row, e)] if len(ps) == 1 else [],
                        jsL=[(m[1], abs(x)) for m, x in zip(frow, f)] if f else []))
    return d, ps, out


def report207(d, results):
    """lines on (207) at one d from the models at each n, a prime or two primes"""
    tot, consts, bare, js, jsL = Counter(), set(), set(), defaultdict(set), defaultdict(set)
    for ps, out in results:
        w = len(ps)
        for r in out:
            tot[w, "n"] += 1
            tot[w, "law"] += len(r["law"]) == 1 and "≠" not in r["law"]
            consts |= r["law"]
            if len(r["bare"]) == 1:
                bare |= r["bare"]
            tot[w, "2g"] += len(r["double"]) == 1 and "≠" not in r["double"]
            tot[w, "base"] += len(r["base"]) == 1 and "≠" not in r["base"]
            if r["lattice"] is not None:
                tot[w, "L n"] += 1
                tot[w, "L"] += r["lattice"] == r["law"] and "≠" not in r["law"]
                tot[w, "2L"] += len(r["lattice2"]) == 1 and "≠" not in r["lattice2"]
            for j, v in r["js"]:
                js[j].add(v)
            for j, v in r["jsL"]:
                jsL[j].add(v)
    c = sorted(consts, key=str)
    name = "e_g" if d != 7 else "(e_g − e_1)"
    one = sum(len(v) == 1 for v in js.values())
    per_j = "" if d == 7 else f"|e_g| one value per j(E/ℓ_g) at {one} of {len(js)} j; "
    cname = ", ".join(x if x == "≠" else " + ".join(f"{v}{s}" for v, s in zip(x, ("", "ι")) if v) for x in c)
    n = sum(tot[w, "n"] for w in (1, 2))
    return [f"d = {d}: (207) λ·{name} over E_k(E/ℓ_g) − λ^k·E_k(E), k = {(d + 1) // 2}, and λ·D_g over Σ_S ±E_k at two "
            f"primes: one constant at every g in {tot[1, 'law']} of {tot[1, 'n']} cases at primes and "
            f"{tot[2, 'law']} of {tot[2, 'n']} at two primes, n below {TOP_P}; {len(c)} constant over all, {cname} mod "
            f"{d}; {per_j}"
            f"controls: without λ {len(bare)} constants; e_2g for e_g one constant in {tot[1, '2g'] + tot[2, '2g']} "
            f"of {n}; base line other than ker λ one constant in {tot[1, 'base'] + tot[2, 'base']} of {n}",
            f"d = {d}: (207) at every lattice L of P¹(Z/n), λ·(e(L) − e(L_0)) over E_k(E/ℓ_L) − E_k(E/ℓ_0): the "
            f"constant of (207) at every L in {tot[1, 'L']} of {tot[1, 'L n']} cases at primes and {tot[2, 'L']} of "
            f"{tot[2, 'L n']} at two primes; " + ("" if d == 7 else
            f"|e(L) − e(L_0)| one value per j(E/ℓ_L) at {sum(len(v) == 1 for v in jsL.values())} of {len(jsL)} j, "
            f"{'the' if all(jsL[j] == js[j] for j in js) and set(jsL) == set(js) else 'not the'} values at primes; ") +
            f"control, 2L for L: one constant in {tot[1, '2L'] + tot[2, '2L']} of {tot[1, 'L n'] + tot[2, 'L n']}"]
