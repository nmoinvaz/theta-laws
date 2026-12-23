import sys, random, itertools
sys.path.insert(0, "/home/sprite/w21/laws")
from collections import Counter
from multiprocessing import get_context
import inert_262 as Q, inert_259 as P, inert_259_kappa as K, inert_local2 as LL

def local_u(en, xi_el, rng, tries=4000):
    """u in L with xi - u^2 a nonzero square in L_w"""
    pari = en.pari
    w = pari.idealprimedec(en.L, 2)[0]
    theta = pari.Mod(pari("t"), en.Lpol)
    for _ in range(tries):
        j = rng.choice([0, 1, 2, 3])
        u = pari.lift(sum(rng.randint(-20, 20) * theta ** i for i in range(3))) / 2 ** j
        t = pari.lift(pari.Mod(xi_el - u * u, en.Lpol))
        if t == 0:
            continue
        if int(pari.nfeltval(en.L, t, w)) % 2 == 0 and int(pari.nfislocalpower(en.L, w, t, 2)):
            return u
    return None

def run(d, k, Qb, nmax, ntw, seed=1):
    en = Q.engine(d, 400)
    pari = en.pari; pari.setrand(1)
    rng = random.Random(seed)
    sets, extra = Q.pick_sets(en, k, Qb, 0)
    E = en.E
    ns_cache = {}
    def cache_ns(nm):
        if nm not in ns_cache: ns_cache[nm] = P.family_ns(pari, E, d, nm)
        return ns_cache[nm]
    rows = []
    with get_context("spawn").Pool(3, initializer=Q.ainit, initargs=(d,)) as pool:
        for T in sets:
            g = LL.group_info(en, T)
            if g["r"] != 2: continue
            r, G = 2, g["G"]
            xs = [en.element(m, T) for m in G]
            tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
            engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
            c0 = (1,) + (1,) * k; c2 = (5,) + (1,) * k
            ns = [n for n in cache_ns(nmax) if Q.label_of(n, T) in (c0, c2)]
            sel = [n for n in ns if Q.label_of(n, T) == c0][:ntw] + [n for n in ns if Q.label_of(n, T) == c2][:ntw]
            f = {n: Q.fund(Q.prod(T) * n) for n in sel}
            got, fb = Q.ranks(pool, set(f.values()))
            data = {n: got[f[n]][2] for n in sel}
            from sympy import factorint
            primes = sorted({p for n in data for p in factorint(n)})
            label = lambda n: Q.label_of(n, T)
            fcache = {}
            for e, x in K.options(tab, 1, 2):
                if tab[e][1][0] or tab[x][1][0] == 1:   # want B2: both nonzero at 2
                    continue
                fld = Q.field(en, T, tab, e, fcache)
                sol = Q.norm_solutions(en, T, fld, engm[x])
                if sol is None: continue
                al = Q.alpha_of(pari, fld, sol[0])
                F = fld["F"]
                raw = {(0, 1): Q.symbol_vec(pari, F, al, primes)}
                _, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw)
                assert multi == 0
                b2 = Mc[c0][(0, 1)] ^ Mc[c2][(0, 1)]
                xi_el = tab[e][0]
                u = local_u(en, xi_el, rng)
                if u is None:
                    rows.append((d, T, e, x, b2, None)); continue
                R = fld["R"]
                nu_rel = pari(f"Mod(({xi_el}) + ({u})*x, x^2 - ({xi_el}))")
                nu = pari.rnfeltreltoabs(R, nu_rel)
                al2 = pari.lift(pari.Mod(al, F.nf_get_pol()) * pari.Mod(pari.lift(nu), F.nf_get_pol()))
                try:
                    S = LL.b1_parity(en, fld, al2)
                except AssertionError as ex:
                    S = "x"
                w = pari.idealprimedec(en.L, 2)[0]
                vu = int(pari.nfeltval(en.L, u, w)) if u != 0 else 99
                vv = int(pari.nfeltval(en.L, pari.lift(pari.Mod(xi_el - u * u, en.Lpol)), w)) // 2
                vx = int(pari.nfeltval(en.L, xi_el, w))
                rows.append((d, T, e, x, b2, S, vu, vv, vx))
    return rows

if __name__ == "__main__":
    d = int(sys.argv[1]); k = int(sys.argv[2]); Qb = int(sys.argv[3])
    rows = run(d, k, Qb, 8000 if k > 1 else 8000, 12)
    c = Counter((r[4] ^ r[5], r[6], r[7], r[8]) for r in rows if r[5] in (0, 1) and len(r) > 6)
    print(d, k, dict(c))
