"""Law (256) at q > 200 from local data only, against ellrank, in proofs/inert-256-q.md.

For d in {11, 19, 43, 67, 163} and q inert in K = Q(√−d) with P_E ∈ 2E(F_q), the prediction of the page is

  κ(q)  = P_2 + [q ≡ 3 mod 4] + N_{3@1}(g) + N_{3@2}(g) + R_2(g)            (inert-kappa-3.md, Theorem 5)
  α*    = g · (−1)^{b_1} 2^{b_2},   b_1 = ℓ_2(−1),  b_2 = ℓ_2(−d)          (g = g° the normalized generator)
  S_q   = {p cell prime : α* is a nonsquare mod a prime of F of degree 3 over p}
  [s(−m) = 2] = κ(q) + #{p | n : p ∈ S_q}  (mod 2).

Everything is computed in the fixed fields L and F at the primes over q: the eligibility test and P_2 in E(F_q), the
alignment of the primes of F over q by the residues of √ξ_E (inert_base.align_data), one principal ideal test in F,
the Hilbert symbols of g at the primes over 2, and the symbols of α* at primes of degree 3 over the cell primes of n.
No Selmer group, no ellrank and no class group that depends on q. The generator is that of nwinit of
inert_kappa_field.py: g_0 totally positive generator of the other prime of degree 2 over q (the aligned one gives the
symbol N_{3@2}); at d = 19 times η_0 where (N_{F/L}(g_0), t − 4)_{w_2} = −1; at d = 43, 163 times a totally positive
generator of 𝔚_a 𝔚_b where [β is a nonsquare at 𝔮_2] (Lemma 6), the lemma's β being nu_beta of the script.

The check: ellrank at every twist of the family F_q with n ≤ NMAX (m = q n or 4 q n): r_2 + s = 2 and
[s = 2] ≡ κ + n_S(m). ellrank is called with ellrankinit(E) and, where PARI 2.19.1 raises "bug in ellrank", directly on
the twist (counted, none skipped). Controls that fail: α in place of α*, 1 − κ, κ and S of the next q.
--units K multiplies g_0 by K random totally positive units (not squares) before the normalization: κ and S_q must not
change, only g, N_{3@1}, N_{3@2}, R_2, b_1, b_2 may.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 30 --nmax 40
       uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 19 43 67 163 --near 10000
       --nnear 10 --nmax 20 --workers 3 [--units 2] [--noellrank]
"""

import argparse
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2
import numpy as np

import inert_262 as Q
import inert_base as B
import inert_kappa as KK
import inert_kappa_field as KF
from inert_256_fit import family
from inert_256_q import twist_rank
from inert_257 import inert_primes

_c = {}
EXPECT48 = {11: 9, 19: 9, 43: 10, 67: 7, 163: 13}


def winit(d):
    c = KF.nwinit(d)
    pari, Lb = c["pari"], c["Lb"]
    c["er"] = pari.ellrankinit(c["en"].E)
    w2 = pari.idealprimedec(Lb, 2)
    assert len(w2) == 1
    c["triv2"] = bool(pari.nfislocalpower(Lb, w2[0], c["xiE"], 2))
    assert c["triv2"] == (d == 19)
    c["etas"] = []
    if d == 19:
        c8 = [m for m in c["Zeven"] if m][0]
        c["etas"] = [c["sgn_elts"][e] for e in c["upos"] if KF.lclass(c, KF.rel_norm(c, c["sgn_elts"][e])) == c8]
        assert c["etas"]
    c["betas"] = all_betas(c) if d in (43, 163) else []
    pari.allocatemem(2 * 10 ** 9)
    _c.clear()
    _c.update(c)
    return c


def all_betas(c):
    """every class β of L(S_0, 2) with the two properties of Lemma 6 (nu_beta of the script takes the least)"""
    import inert_256_fit as FIT
    pari, Lb, d = c["pari"], c["Lb"], c["d"]
    _, a4, a6, _ = FIT.setup(pari, d)
    rng = random.Random(3)
    w2 = [p for p in c["lprs"] if int(p[0]) == 2][0]
    dp = [p for p in c["lprs"] if int(p[0]) == d]
    l2 = [g for D in (1, 3, 5, 7) for g in FIT.local_image(pari, Lb, a4, a6, D, 2, rng)]
    ld = [g for D in (1, 4) for g in FIT.local_image(pari, Lb, a4, a6, D, d, rng)]
    out = []
    for m in sorted(c["lelts"]):
        e = c["lelts"][m]
        if m and all(int(pari.nfhilbert(Lb, g, e, w2)) == 1 for g in l2) and all(
                int(pari.nfhilbert(Lb, g, e, dp[0])) * int(pari.nfhilbert(Lb, g, e, dp[1])) == -1 for g in ld):
            out.append(m)
    assert c["beta"] in out and len(out) > 1
    return out


def nonsq(c, pr, x):
    return KF.nonsq(c["pari"], c["F"], pr, x, 2)


def other_prime_data(c, q):
    """the four primes of F over q in the order aligned deg 1, other deg 1, aligned deg 2, other deg 2, and P_2"""
    assert KK.eligible(c, q)
    fld = dict(F=c["F"], R=c["R"])
    d1, d2, info = B.align_data(c["en"], fld, {0: (c["xiE"],)}, 0, c["xiE"], c["PE"], q)
    pick = [h for h in info if h["in2E"]] or info
    h = pick[0]
    undecided = h["i1"] is None
    assert not undecided or q % 4 == 3, (c["d"], q)
    i1, i2 = (h["i1"], h["i2"]) if not undecided else (0, 0)
    order = [d1[i1], d1[1 - i1], d2[i2], d2[1 - i2]]
    assert [int(p[3]) for p in order] == [1, 1, 2, 2]
    return order, KF.p_bits(c, q)[0], undecided, fld


def normalized_generator(c, q, order, unit=0, choice=0):
    """g° of inert-kappa-3.md, Theorem 5: totally positive, (g°) = 𝔔_2' times primes over d"""
    pari, F, Lb = c["pari"], c["F"], c["Lb"]
    g = KF.totpos(c, KF.generator(c, order[3]))
    if unit:
        g = KF.times(c, g, c["sgn_elts"][unit])
    d = c["d"]
    if d == 19:
        a0 = c["asetF"][len(c["lb"])]
        w2 = [pr for pr in c["fprs"] if int(pr[0]) == 2]
        assert len(w2) == 2
        bit = int(int(pari.nfhilbert(F, g, a0, w2[0])) * int(pari.nfhilbert(F, g, a0, w2[1])) == -1)
        if bit:
            g = KF.times(c, g, c["etas"][choice % len(c["etas"])])
    elif d in (43, 163):
        q2 = [pr for pr in pari.idealprimedec(Lb, q) if int(pr[3]) == 2][0]
        nus = {nonsq_L(c, q2, c["lelts"][m]) for m in c["betas"]}
        assert len(nus) == 1, (d, q)
        if nus.pop():
            g = KF.totpos(c, KF.times(c, g, c["pis"][choice % len(c["pis"])]))
    return g


def nonsq_L(c, pr, x):
    return KF.nonsq(c["pari"], c["Lb"], pr, x, 2)


def predict(c, q, unit=0, choice=0):
    """κ, α*, and the data of the formula, from local data only; seconds"""
    t0 = time.perf_counter()
    pari, F, d = c["pari"], c["F"], c["d"]
    order, P2, undecided, fld = other_prime_data(c, q)
    g = normalized_generator(c, q, order, unit, choice)
    assert all(int(s) > 0 for s in pari.nfeltsign(F, g))
    nrm = int(pari.norm(pari.Mod(g, F.nf_get_pol())))
    assert set(int(p) for p in pari.factor(nrm)[0]) <= {2, d, q}
    assert nrm % (q * q) == 0 and nrm % (q ** 3) != 0
    assert all(int(pari.nfeltval(F, g, pr)) == 0 for pr in order[:3])
    N1, N2 = nonsq(c, order[1], g), nonsq(c, order[2], g)
    r = dict(en=c["en"], fld=fld, xi=c["xiE"], triv2=c["triv2"])
    R2 = KF.ell2_bit(c, r, g, q)
    q3 = int(q % 4 == 3)
    kappa = (P2 + q3 + N1 + N2 + R2) % 2
    b1 = B.ell2(c["en"], fld, c["xiE"], c["triv2"], g, 7, c["zc"])
    b2 = B.ell2(c["en"], fld, c["xiE"], c["triv2"], g, 5, c["zc"])
    astar = B.mul_alpha(pari, F, g, (-1) ** b1 * 2 ** b2)
    for dval in (7, 5):
        assert B.ell2(c["en"], fld, c["xiE"], c["triv2"], astar, dval, c["zc"]) == 0, (d, q)
    assert all(int(pari.nfeltval(F, astar, pr)) == 0 for pr in order[:3])
    assert {int(s_) < 0 for s_ in pari.nfeltsign(F, astar)} == {bool(b1)}
    return dict(q=q, kappa=kappa, g=g, astar=astar, b1=b1, b2=b2, P2=P2, q3=q3, N1=N1, N2=N2, R2=R2,
                undecided=undecided, secs=time.perf_counter() - t0)


def s_set(c, alpha, primes):
    """the cell primes p at which alpha is a nonsquare mod a prime of degree 3 (both agree)"""
    vec = Q.symbol_vec(c["pari"], c["F"], alpha, primes)
    return {p for p, v in vec.items() if v}


def count(S, n):
    return sum(1 for p in S if n % p == 0)


def bits(r):
    return tuple(r[k] for k in ("b1", "b2", "N1", "N2", "R2"))


def pair_job(args):
    try:
        return pair_run(args)
    except Exception:
        import traceback
        return dict(q=args[0], error=f"q = {args[0]} " + traceback.format_exc())


def pair_run(args):
    q, nmax, mmax, units, ell = args
    c = _c
    pari, d = c["pari"], c["d"]
    res = predict(c, q)
    fam, cell = family(pari, c["en"].E, d, q, min(4 * q * nmax, mmax))
    fam = {m: n for m, n in fam.items() if n <= nmax}
    top = max(fam.values(), default=1)
    primes = sorted(p for p in cell if p <= top)
    t1 = time.perf_counter()
    S = s_set(c, res["astar"], primes)
    S_g = s_set(c, res["g"], primes)
    res["t_symbols"] = time.perf_counter() - t1
    res.update(S=sorted(S), S_g=sorted(S_g), fam=fam, nprimes=len(primes), units=[])
    rng = random.Random(q)
    for _ in range(units):
        e = rng.choice(c["upos"])
        r2 = predict(c, q, unit=e, choice=rng.randrange(12))
        S2 = s_set(c, r2["astar"], primes)
        res["units"].append(dict(e=e, kappa=r2["kappa"], same_S=S2 == S, g_changed=r2["g"] != res["g"],
                                 bits_changed=bits(r2) != bits(res)))
    if ell:
        ranks = {}
        for m in sorted(fam):
            t1 = time.perf_counter()
            try:
                r1, rr2, s, fb = twist_rank(pari, c["en"].E, c["er"], m)
            except cypari2.PariError as e:
                if "stack overflows" not in str(e):
                    raise
                pari.allocatemem(2 * 10 ** 9)
                res["retries"] = res.get("retries", 0) + 1
                try:
                    r1, rr2, s, fb = twist_rank(pari, c["en"].E, c["er"], m)
                except cypari2.PariError as e2:
                    if "stack overflows" not in str(e2):
                        raise
                    res["nomem"] = res.get("nomem", []) + [m]
                    continue
            res.setdefault("rank_secs", []).append((m, time.perf_counter() - t1))
            ranks[m] = (rr2, s, fb)
        res["ranks"] = ranks
    for k in ("g", "astar"):
        res[k] = str(res[k])
    return res


def candidates(d, lo, first, near, nnear, qmax=10 ** 9):
    c = _c
    qs = inert_primes(c["pari"], d, max(20000, 2 * near))
    out = []
    for q in qs:
        if len(out) >= first or q > qmax:
            break
        if q > lo and KK.eligible(c, q):
            out.append(q)
    k = 0
    for q in qs:
        if k >= nnear:
            break
        if q >= near and KK.eligible(c, q):
            out.append(q)
            k += 1
    return out


def run(d, a):
    t0 = time.time()
    c = winit(d)
    qs = candidates(d, a.lo, a.first, a.near, a.nnear, a.qmax)
    jobs = [(q, a.nmax, a.mmax, a.units, not a.noellrank) for q in qs]
    with get_context("spawn").Pool(a.workers, initializer=winit, initargs=(d,)) as pool:
        rows = sorted(pool.imap_unordered(pair_job, jobs), key=lambda r: r["q"])
    for r in rows:
        assert "error" not in r, r["error"]
    return c, rows, time.time() - t0


def report(d, rows, a, wall, ell):
    kinds = Counter()
    tw = fails = f_alpha = f_one = f_other = 0
    s2 = fb = sel = 0
    ctl_alpha_pairs = 0
    unit_bad = unit_n = unit_g = unit_b = 0
    ell_secs = []
    retries = nomem = 0
    t_pred = []
    print(f"d = {d}: {len(rows)} eligible q, n <= {a.nmax}, m <= {a.mmax}, wall {wall:.0f} s")
    print("   q   q%8  kappa b1 b2  P2 N1 N2 R2  twists  s=2  fail  |S|  t_local(s)")
    for i, r in enumerate(rows):
        t_pred.append(r["secs"])
        S, Sg = set(r["S"]), set(r["S_g"])
        nxt = rows[(i + 1) % len(rows)]
        Sx = set(nxt["S"])
        pairs = []
        for m, n in r["fam"].items():
            pairs.append((m, n, count(S, n)))
        bad = 0
        nomem += len(r.get("nomem", []))
        for m, n, nS in pairs:
            if ell and m in r.get("nomem", []):
                tw -= 1
                continue
            if ell:
                r2, s, f = r["ranks"][m]
                fb += f
                sel += r2 + s == 2
                assert r2 + s == 2, (d, r["q"], m)
                s2 += s == 2
                truth = int(s == 2)
            else:
                truth = None
            pred = (r["kappa"] + nS) % 2
            if ell:
                bad += pred != truth
                f_alpha += ((r["kappa"] + count(Sg, n)) % 2) != truth
                f_one += (1 - pred) != truth
                f_other += ((nxt["kappa"] + count(Sx, n)) % 2) != truth
        ctl_alpha_pairs += S != Sg
        tw += len(pairs)
        fails += bad
        kinds[(r["undecided"],)] += 1
        for u in r["units"]:
            unit_n += 1
            unit_bad += not (u["same_S"] and u["kappa"] == r["kappa"])
            unit_g += u["g_changed"]
            unit_b += u["bits_changed"]
        s2q = sum(1 for m in r["fam"] if ell and m in r["ranks"] and r["ranks"][m][1] == 2)
        ell_secs += [t for _, t in r.get("rank_secs", [])]
        retries += r.get("retries", 0)
        print(f"{r['q']:6d} {r['q'] % 8:3d} {r['kappa']:5d} {r['b1']:3d}{r['b2']:3d}  {r['P2']:2d} {r['N1']:2d} "
              f"{r['N2']:2d} {r['R2']:2d}  {len(pairs):6d} {s2q:4d} {bad:5d} {len(S):4d}  {r['secs']:.3f}")
    print(f"  twists {tw}; failures of the law {fails}; r2 + s = 2 at {sel}; s = 2 at {s2}; ellrank direct call "
          f"(PARI bug) at {fb}; stack overflow retried after allocatemem at {retries}; "
          f"twists not computed, PARI stack of 2 GB too small: {nomem}")
    print(f"  prediction from local data: mean {np.mean(t_pred):.3f} s, max {np.max(t_pred):.3f} s per q"
          + (f"; ellrank: mean {np.mean(ell_secs):.3f} s, max {np.max(ell_secs):.3f} s per twist" if ell_secs else ""))
    print(f"  controls, failures of the twists: alpha in place of alpha* {f_alpha} ({ctl_alpha_pairs} q with S(alpha) "
          f"!= S(alpha*)); 1 - kappa {f_one}; kappa and S of the next q {f_other}")
    if a.units:
        print(f"  other generators g_0 * eps (eps totally positive unit, other eta_0 or W_a W_b, other beta; {unit_n} "
              f"generators, {unit_g} different from g, {unit_b} with some of b_1, b_2, N_3@1, N_3@2, R_2 different): "
              f"kappa and S_q unchanged at {unit_n - unit_bad} of {unit_n}")
    print(f"  q with undecided alignment (P_E mod q a 2-torsion point, q = 3 mod 4): "
          f"{kinds.get((True,), 0)}", flush=True)
    if a.qmax == 200 and a.lo == 2:
        assert len(rows) == EXPECT48[d], (d, len(rows))
    assert fails == 0 or not ell
    assert unit_bad == 0
    if ell:
        assert f_one == tw and (tw < 100 or (f_alpha > 0 and f_other > 0))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="+", default=[11, 19, 43, 67, 163])
    ap.add_argument("--lo", type=int, default=200)
    ap.add_argument("--first", type=int, default=30)
    ap.add_argument("--near", type=int, default=10 ** 4)
    ap.add_argument("--nnear", type=int, default=10)
    ap.add_argument("--nmax", type=int, default=30)
    ap.add_argument("--mmax", type=int, default=400000)
    ap.add_argument("--qmax", type=int, default=10 ** 9)
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--units", type=int, default=0)
    ap.add_argument("--noellrank", action="store_true")
    a = ap.parse_args()
    for d in a.d:
        c, rows, wall = run(d, a)
        report(d, rows, a, wall, not a.noellrank)


if __name__ == "__main__":
    main()
