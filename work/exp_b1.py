import argparse
import itertools
import random
import sys
import time
from collections import Counter
from multiprocessing import get_context

sys.path.insert(0, "/home/sprite/w25/laws")
from sympy import factorint  # noqa: E402

import inert_259 as P  # noqa: E402
import inert_259_kappa as K  # noqa: E402
import inert_262 as Q  # noqa: E402
import inert_local2 as LL  # noqa: E402


def find_zD(en, fld, xi, Dval, seed, prec=9, tries=4000):
    """z in F = L(sqrt xi) with N(z) = Dval (1 + O(w^prec)): z = a + b rho, a by digits of a uniformizer"""
    pari, L, Lpol = en.pari, en.L, en.Lpol
    w = pari.idealprimedec(L, 2)[0]
    pi = pari.Mod(en.prime_gen(w), Lpol)
    rng = random.Random(seed)
    theta = pari.Mod(pari("t"), Lpol)
    pis = [pari.Mod(1, Lpol)]
    for _ in range(prec + 14):
        pis.append(pis[-1] * pi)

    def val(x):
        return int(pari.nfeltval(L, pari.lift(x), w)) if x != 0 else 10 ** 6

    for _ in range(tries):
        b = pari.Mod(sum(rng.randint(-6, 6) * theta ** i for i in range(3)), Lpol)
        t = pari.Mod(sum(rng.randint(-6, 6) * theta ** i for i in range(3)), Lpol)
        if t == 0:
            continue
        c = pari.Mod(xi, Lpol) * b * b + Dval * t * t
        if c == 0 or val(c) % 2 or val(c) > 6 or not int(pari.nfislocalpower(L, w, pari.lift(c), 2)):
            continue
        v0 = val(c) // 2
        cand = [pari.Mod(0, Lpol)]
        for j in range(v0, v0 + prec + 6):
            nxt = []
            for a in cand:
                for eps in (0, 1):
                    a2 = a + eps * pis[j]
                    if val(a2 * a2 - c) >= min(2 * j, j + 3 + v0):
                        nxt.append(a2)
            cand = nxt[:64]
            if not cand:
                break
        for a in cand:
            if val(a * a - c) >= prec + 2 * v0 + 2 * val(t):
                ti = pari.lift(1 / t)
                return pari.rnfeltreltoabs(fld["R"], pari(
                    f"Mod((({pari.lift(a)}) + ({pari.lift(b)})*x) * ({ti}), x^2 - ({xi}))"))
    raise RuntimeError("no z")


def beta_sym(en, fld, al, u):
    """[(u, Tr α + 2η)_{L_w} = -1] for B1: eta^2 = N(alpha); at both primes of L(sqrt(N alpha)) over 2"""
    pari, L0, Lpol = en.pari, en.L, en.Lpol
    R = fld["R"]
    nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
    tr = pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, al)))
    pol = pari("x") ** 2 - nrm
    eq = pari.rnfequation(L0, pol, 1)
    F2 = pari.nfinit(eq[0])
    R2 = pari.rnfinit(L0, pol)
    beta = pari.lift(pari.rnfeltreltoabs(R2, pari.Mod(pari.Mod(tr, Lpol) + 2 * pari.Mod(pari("x"), pol), pol)))
    out = set()
    for pr in pari.idealprimedec(F2, 2):
        out.add(int(pari.nfhilbert(F2, u, beta, pr) == -1))
    return out


def stretch_b1(en, T, tab, engm, fcache, data, primes, label, c0, c1, c2):
    pari, d = en.pari, en.d
    rows = []
    for e, x in K.options(tab, 1, 2):
        fld = LL.det_field(en, T, tab, e, fcache)
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is None:
            continue
        al = Q.alpha_of(pari, fld, sol[0])
        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        F = fld["F"]
        raw = {(0, 1): Q.symbol_vec(pari, F, al, primes)}
        _, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw)
        assert multi == 0, (T, e, x)
        A = Mc[c0][(0, 1)]
        b1 = A ^ Mc[c1][(0, 1)]
        b2 = A ^ Mc[c2][(0, 1)]
        typ = "A" if tab[e][1][0] else "B1" if tab[x][1][0] else "B2"
        row = dict(type=typ, A=A, b1=b1, b2=b2)
        if typ == "A":
            row["h1"] = LL.hilb_at2(pari, F, -1, al)
        else:
            z1, _ = None, None
            zm1 = find_zD(en, fld, tab[e][0], -1, seed=e)
            row["hz"] = LL.sym_P(pari, F, al, zm1)
            if typ == "B1":
                row["hb"] = beta_sym(en, fld, al, -1)
        rows.append(row)
    return rows


def run(a):
    t0 = time.time()
    for d in a.d:
        en = Q.engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        sets, _ = Q.pick_sets(en, 1, a.Q, 0)
        E = en.E
        ns_cache = {}

        def cache_ns(nmax, E=E, d=d, pari=pari):
            if nmax not in ns_cache:
                ns_cache[nmax] = P.family_ns(pari, E, d, nmax)
            return ns_cache[nmax]

        res = Counter()
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            for T in sets[a.skip:a.skip + a.limit if a.limit else None]:
                g = LL.group_info(en, T)
                if g["r"] < 2:
                    continue
                r, G = g["r"], g["G"]
                xs = [en.element(m, T) for m in G]
                tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
                engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
                k = 1
                c0, c1, c2 = (1,) + (1,) * k, (7,) + (1,) * k, (5,) + (1,) * k
                ns = [n for n in cache_ns(a.nmax) if Q.label_of(n, T) in (c0, c1, c2)]
                sel = []
                for c in (c0, c1, c2):
                    sel += [n for n in ns if Q.label_of(n, T) == c][:a.ntw]
                f = {n: Q.fund(Q.prod(T) * n) for n in sel}
                got, fb = Q.ranks(pool, set(f.values()))
                data = {}
                for n in sel:
                    r0, r1, s = got[f[n]]
                    assert r1 + s == r
                    data[n] = s
                primes = sorted({p for n in data for p in factorint(n)})
                label = lambda n: Q.label_of(n, T)  # noqa: E731
                fcache = {}
                rows = stretch_b1(en, T, tab, engm, fcache, data, primes, label, c0, c1, c2)
                for row in rows:
                    t = row["type"]
                    res[(t, "n")] += 1
                    res[(t, "b1=1")] += row["b1"]
                    if t == "A":
                        res[(t, "b1=(-1,al)")] += row["b1"] == row["h1"][0] == row["h1"][1]
                    else:
                        res[(t, "b1=hz")] += row["b1"] == row["hz"]
                        res[(t, "b1^hz=1")] += row["b1"] != row["hz"]
                        if t == "B1":
                            res[(t, "b1=hb")] += {row["b1"]} == row["hb"]
                print(d, T, [(r_["type"], r_["b1"], r_.get("h1"), r_.get("hz"), r_.get("hb")) for r_ in rows],
                      f"{time.time() - t0:.0f}s", flush=True)
        print("TOTAL", d, dict(res), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(Q.DS))
    ap.add_argument("--Q", type=int, default=200)
    ap.add_argument("--Qpool", type=int, default=400)
    ap.add_argument("--nmax", type=int, default=8000)
    ap.add_argument("--ntw", type=int, default=12)
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--skip", type=int, default=0)
    run(ap.parse_args())
