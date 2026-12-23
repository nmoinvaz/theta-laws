"""Exploration (draft): B2 bases, b_2 from the fit against [(alpha, z0)_P = -1], N_{F/L}(z0) = -d at w.

Notes (kept here because work/NOTES.md could not be written by Bash):
 - L_w = Q_2(cbrt 2); xi nonsquare in L_w  =>  F_P/L_w ramified (N(-d) = (-d)^3 nonsquare in Q_2).
 - B2: xi' = xi s^2 in L_w, F_P(sqrt alpha)/L_w cyclic quartic, chi = y + 2 b_L, b~ = (1/2) chi o Ver,
   a_2 = [(alpha, z0)_{F_P} = -1] + inv R.
"""

import sys

sys.path.insert(0, "/home/sprite/w23/laws")
import argparse  # noqa: E402
import random  # noqa: E402
from collections import Counter  # noqa: E402
from multiprocessing import get_context  # noqa: E402

import inert_259 as P  # noqa: E402
import inert_259_kappa as K  # noqa: E402
import inert_262 as Q  # noqa: E402
import inert_local2 as LC  # noqa: E402


def find_z0(en, fld, e, tab, tries=400000, seed=5, prec=9):
    """z0 in F with N_{F/L}(z0) / (-d) = 1 mod w^prec, so N(z0) = -d exactly in L_w"""
    pari, L, Lpol, d = en.pari, en.L, en.Lpol, en.d
    w = pari.idealprimedec(L, 2)[0]
    xi = tab[e][0]
    rng = random.Random(seed)
    theta = pari.Mod(pari("t"), Lpol)
    R = fld["R"]
    for _ in range(tries):
        a, b, t = (pari.lift(sum(rng.randint(-6, 6) * theta ** i for i in range(3))) for _ in range(3))
        if t == 0:
            continue
        nm = pari.lift(pari.Mod(a * a - xi * b * b + d * t * t, Lpol))
        if nm != 0 and int(pari.nfeltval(L, nm, w)) - 2 * int(pari.nfeltval(L, t, w)) < prec:
            continue
        ti = pari.lift(1 / pari.Mod(t, Lpol))
        z = pari.rnfeltreltoabs(R, pari(f"Mod((({a}) + ({b})*x) * ({ti}), x^2 - ({xi}))"))
        return z
    return None


def sym_z0(en, fld, al, z0):
    pari, F = en.pari, fld["F"]
    out = set()
    for pr, e_, f_ in LC.primes2(pari, F):
        out.add(int(pari.nfhilbert(F, al, z0, pr) == -1))
    assert len(out) == 1
    return out.pop()


def stretch(en, T, tab, engm, fcache, data, primes, label, c0, c2):
    pari, d = en.pari, en.d
    rows = []
    for e, x in K.options(tab, 1, 2):
        fld = LC.det_field(en, T, tab, e, fcache)
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is None:
            continue
        al = Q.alpha_of(pari, fld, sol[0])
        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        F = fld["F"]
        raw = {(0, 1): Q.symbol_vec(pari, F, al, primes)}
        _, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw)
        assert multi == 0
        b2 = Mc[c0][(0, 1)] ^ Mc[c2][(0, 1)]
        typ = "A" if tab[e][1][0] else "B1" if tab[x][1][0] else "B2"
        z0 = find_z0(en, fld, e, tab) if typ != "A" else None
        s = sym_z0(en, fld, al, z0) if z0 is not None else None
        w_ = pari.idealprimedec(en.L, 2)[0]
        dv = int(pari.idealval(en.L, pari.rnfdisc(en.L, pari('x^2 - (%s)' % tab[e][0]))[0], w_))
        rows.append(dict(type=typ, b2=b2, sym=s, e=e, x=x, dv=dv))
    return rows


def run(args):
    d, T = args
    en = Q.engine(d, 400)
    pari = en.pari
    pari.setrand(1)
    g = LC.group_info(en, T)
    r, G = g["r"], g["G"]
    xs = [en.element(m, T) for m in G]
    k = len(T)
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
    c0 = (1,) + (1,) * k
    c2 = (5,) + (1,) * k
    import inert_local2 as LCm
    return d, T, r, tab, engm, c0, c2


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=19)
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--Q", type=int, default=60)
    ap.add_argument("--limit", type=int, default=6)
    ap.add_argument("--nmax", type=int, default=4000)
    ap.add_argument("--ntw", type=int, default=12)
    a = ap.parse_args()
    d = a.d
    en = Q.engine(d, 400)
    pari = en.pari
    pari.setrand(1)
    sets, _ = Q.pick_sets(en, a.k, a.Q, 0)
    sets = sets[: a.limit]
    E = en.E
    ns = P.family_ns(pari, E, d, a.nmax)
    tot = Counter()
    with get_context("spawn").Pool(3, initializer=Q.ainit, initargs=(d,)) as pool:
        for T in sets:
            g = LC.group_info(en, T)
            if g["r"] != 2:
                continue
            r, G = g["r"], g["G"]
            xs = [en.element(m, T) for m in G]
            k = len(T)
            tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
            engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
            c0 = (1,) + (1,) * k
            c2 = (5,) + (1,) * k
            sel_ns = [n for n in ns if Q.label_of(n, T) in (c0, c2)]
            sel = [n for n in sel_ns if Q.label_of(n, T) == c0][: a.ntw] + [
                n for n in sel_ns if Q.label_of(n, T) == c2][: a.ntw]
            f = {n: Q.fund(Q.prod(T) * n) for n in sel}
            got, fb = Q.ranks(pool, set(f.values()))
            data = {n: got[f[n]][2] for n in sel}
            from sympy import factorint
            primes = sorted({p for n in data for p in factorint(n)})
            label = lambda n: Q.label_of(n, T)  # noqa: E731
            fcache = {}
            rows = stretch(en, T, tab, engm, fcache, data, primes, label, c0, c2)
            for row in rows:
                lam = (tab[row["e"]][0],)
                tot[(row["type"], row["dv"], row["b2"], row["sym"])] += 1
                print(d, T, row["type"], "e", row["e"], "x", row["x"], "b2", row["b2"], "sym", row["sym"],
                      "sum", None if row["sym"] is None else row["b2"] ^ row["sym"], flush=True)
    print(sorted(tot.items(), key=str))
