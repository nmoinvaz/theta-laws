"""Law (258): the 2-Selmer rank of the twists by two inert primes, m = q1 q2 n, at the five d of (190).

For d = 11, 19, 43, 67, 163, K = Q(√−d), E the curve of conductor d² with CM by O_K, L = Q(E[2]), V = E[2], and
q1 ≠ q2 odd primes inert in K. The family is D = −m, m = q1 q2 n or 4 q1 q2 n, n odd and squarefree, every prime of n
inert in L. D is a nonsquare at d. The claim, proved in proofs/inert-258.md: with W = H¹(G_{2,d}, V), A⁻ ⊂ W the classes
in the line of E at 2 and in H¹_f(Q_d, E^(−1)), a = dim A⁻, φ_q(x) = [x is a nonsquare at the degree-1 prime of L over
q] on A⁻, and v = dim ⟨φ_q1, φ_q2⟩, Sel_2(E^(D)) is one group for every D of the family, of dimension

  a = 0 (d = 11, 19, 67)   2 if c = 0, 0 if c = 1
  a = 2 (d = 43, 163)      0 if v = 2; 2 if v = 1; 4 if v = 0 and c = 0; 2 if v = 0 and c = 1

where S^(q) is the group of classes of H¹(G_{2,d,q}, V) in the lines at 2 and d, with no condition at q, x^(q) a class
of S^(q) outside A⁻ (it exists where φ_q = 0), and c = [x^(q1) is a nonsquare at the degree-1 prime of L over q2]. The
steps:

  arith    q inert in K gives q = 𝔮₁𝔮₂ in L of degrees 1 and 2. E(R) is connected. For each class mod 8 the least prime
           inert in L is listed: p₁ ≡ q1 q2 (mod 8) makes F = Q(√(q1 q2 p1)) split at 2, d and ∞.
  base     W has 3 nonzero classes. The image at 2 of E^(D)(Q_2)/2 is the line of E in the four classes of D at 2. A⁻ is
           computed with the line of E^(−1) at d. ξ_E, the Kummer class of P_E, is in W, and φ_q(ξ_E) = 0 exactly where
           P_E ∈ 2E(F_q), which is (257).
  phi      φ_q for every inert q, and v for every pair.
  relaxed  S^(q) from L({2, d, q}, 2): dim S^(q) = dim ker φ_q + 1 (MR Lemma 3.2). Where φ_q = 0, every class of S^(q)
           lies in the line ℓ_q at q (the line of the q-family of (257), not the unramified line), and 2^a of the
           2^(a+1) classes are ramified at q.
  c        c12 = c(q1, q2) is the same for every x^(q1) where φ_q2 = 0, and c12 = c21 (reciprocity).
  check    ellrank at the twist by −m, m = q1 q2 or 4 q1 q2, r₂ + s against the table at all pairs q1 < q2 ≤ Q; at
           pairs with φ_q1 = φ_q2 = 0 to Q0; and at m = q1 q2 n for several n (primes and products of two primes).
  bsd      at the pairs with q2 ≤ Q1 and every twist of their families with m ≤ T, PARI's BSD quotient: where the
           table gives rank 0, L(E^(D), 1) ≠ 0, #Ш is odd and √(dm) L/Ω = 8 #Ш, Ω the real period of E; at the other
           pairs, the control, L = 0 or #Ш is even.
controls: c ignored fails where c = 1 and v = 0 (all d); v computed on W in place of A⁻ fails at d = 11, 19, 67; v from
φ_q1 alone fails at d = 43, 163; S^(q) built with the line of E at d (D a square there) in place of E^(−1) fails at
d = 11, 19, 67 (at d = 43, 163 it gives the same c).

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_258.py [--d 11 ...] [--workers 3]
       [--T 20000] [--Q1 60]
"""

import argparse
import itertools
import math
import random
import time
from multiprocessing import get_context

import cypari2
import numpy as np

from inert_255_proof import in_span
from inert_256_fit import cell_prime_table, h1_classes, local_image, same_class, setup
from inert_257 import CLASSES, arith_step, inert_primes, kummer_class, local_step
from inert_sha import sieve
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)
BOUNDS = {11: (400, 0), 19: (400, 0), 67: (400, 0), 43: (300, 1000), 163: (300, 1000)}
QN = 100
_st = {}
_bsd = {}


def fund(m):
    return m if m % 4 == 3 else 4 * m


def f2_rank(vs):
    rows = [int("".join(map(str, v)), 2) for v in vs if any(v)]
    r = 0
    while rows:
        top = max(rows)
        rows.remove(top)
        if top:
            r += 1
            rows = [x ^ top if x >> (top.bit_length() - 1) & 1 else x for x in rows]
    return r


def deg1(pari, L, q):
    return next(pr for pr in pari.idealprimedec(L, q) if int(pr[2]) == 1 and int(pr[3]) == 1)


def odd_at(pari, L, x, q):
    return any(int(pari.nfeltval(L, x, pr)) % 2 for pr in pari.idealprimedec(L, q))


def sym_deg1(pari, L, x, q):
    """the class of x ∈ H¹_ur(Q_q, V) read at the degree-1 prime: 1 if x is a nonsquare there"""
    assert not odd_at(pari, L, x, q)
    return 0 if int(pari.nfislocalpower(L, deg1(pari, L, q), x, 2)) else 1


def base_step(pari, d, a4, a6, Lpol, Lnf, rng):
    L, gens, W = h1_classes(pari, Lpol, (2, d))
    assert len(W) == 3 and int(pari.bnfcertify(L)) == 1
    real = sum(1 for x in pari.polroots(Lpol) if abs(pari.imag(x)) < 1e-20)
    assert real == 1
    line_e = local_image(pari, L, a4, a6, 1, 2, rng)
    assert len(line_e) == 1
    for D in CLASSES.values():
        ln = local_image(pari, L, a4, a6, D, 2, rng)
        assert len(ln) == 1 and all(in_span(pari, L, line_e, g, 2) for g in ln)
    at_nonsq = local_image(pari, L, a4, a6, -1, d, rng)
    at_sq = local_image(pari, L, a4, a6, 1, d, rng)
    assert len(at_nonsq) == len(at_sq) == 1
    am = [i for i, u in enumerate(W) if in_span(pari, L, line_e, u, 2) and in_span(pari, L, at_nonsq, u, d)]
    ctrl = [i for i, u in enumerate(W) if in_span(pari, L, line_e, u, 2) and in_span(pari, L, at_sq, u, d)]
    a = {0: 0, 3: 2}[len(am)]
    assert a == (2 if d in (43, 163) else 0) and len(ctrl) == 1
    xi, _ = kummer_class(pari, d, Lpol)
    i_e = [i for i, u in enumerate(W) if same_class(pari, Lnf, xi, u)]
    assert len(i_e) == 1 and i_e == ctrl
    print(f"base, d = {d}: W has 3 nonzero classes, image at 2 is the line of E in all four classes of D at 2, E(R) "
          f"connected; A⁻ = classes {am}, a = {a}; ξ_E is class {i_e[0]}; control: D a square at d gives A = {ctrl}",
          flush=True)
    return W, am, a, i_e[0]


def init(d, workers_mem):
    pari = cypari2.Pari()
    pari.allocatemem(workers_mem)
    E, a4, a6, Lpol = setup(pari, d)
    L, gens, W = h1_classes(pari, Lpol, (2, d))
    rng = random.Random(1)
    line_e = local_image(pari, L, a4, a6, 1, 2, rng)
    at_nonsq = local_image(pari, L, a4, a6, -1, d, rng)
    am = [i for i, u in enumerate(W) if in_span(pari, L, line_e, u, 2) and in_span(pari, L, at_nonsq, u, d)]
    _st.update(pari=pari, d=d, E=E, er=pari.ellrankinit(E), a4=a4, a6=a6, Lpol=Lpol, L=L, W=W, am=am,
               a={0: 0, 3: 2}[len(am)], fallback=0)


def phi_vec(phiw):
    """φ_q on A⁻ in a basis, from its values on the three classes of W"""
    am = _st["am"]
    vec = tuple(phiw[i] for i in am[:2])
    if len(am) == 3:
        assert phiw[am[2]] == sum(vec) % 2
    return vec


def q_info(args):
    q, full, others = args
    pari, d, a4, a6, Lpol, L, W, a = (_st[k] for k in ("pari", "d", "a4", "a6", "Lpol", "L", "W", "a"))
    phiw = tuple(sym_deg1(pari, L, u, q) for u in W)
    vec = phi_vec(phiw)
    out = dict(q=q, phiw=phiw, vec=vec, heavy=False)
    if not (full or not any(vec)):
        return out
    rng = random.Random(q)
    Lq, _, sel = h1_classes(pari, Lpol, (2, d, q))
    l2 = local_image(pari, Lq, a4, a6, 1, 2, rng)
    at_nonsq = local_image(pari, Lq, a4, a6, -1, d, rng)
    at_sq = local_image(pari, Lq, a4, a6, 1, d, rng)
    lq = local_image(pari, Lq, a4, a6, q, q, rng)
    local_step(pari, d, a4, a6, Lq, q, rng)
    s_q = [u for u in sel if in_span(pari, Lq, l2, u, 2) and in_span(pari, Lq, at_nonsq, u, d)]
    s_e = [u for u in sel if in_span(pari, Lq, l2, u, 2) and in_span(pari, Lq, at_sq, u, d)]
    dim = (len(s_q) + 1).bit_length() - 1
    assert 2 ** dim == len(s_q) + 1 and dim == a - f2_rank([vec]) + 1
    out.update(heavy=True, dim=dim, dim_e=(len(s_e) + 1).bit_length() - 1)
    if any(vec):
        return out
    ram = [u for u in s_q if odd_at(pari, Lq, u, q)]
    assert len(ram) == 2 ** a and all(in_span(pari, Lq, lq, u, q) for u in s_q)
    ram_e = [u for u in s_e if odd_at(pari, Lq, u, q)]
    out["sym"] = {q2: tuple(sym_deg1(pari, Lq, u, q2) for u in ram) for q2 in others if q2 != q}
    out["sym_e"] = {q2: tuple(sym_deg1(pari, Lq, u, q2) for u in ram_e) for q2 in others if q2 != q}
    return out


def twist_ranks(ms):
    pari, E, er = _st["pari"], _st["E"], _st["er"]
    out = []
    for m in ms:
        F = pari.ellinit(pari.elltwist(E, -m))
        fb = 0
        try:
            r = pari.ellrank([er, F])
        except cypari2.PariError:
            r = pari.ellrank(F)
            fb = 1
        out.append((m, int(r[0]), int(r[1]), int(r[2]), fb))
    return out


def ranks(pool, ms):
    ms = sorted(set(ms))
    chunks = [ms[i::24] for i in range(24)]
    res = [r for part in pool.imap_unordered(twist_ranks, chunks) for r in part]
    return {m: (r0, r1, s) for m, r0, r1, s, fb in res}, sum(fb for *_, fb in res)


def c_value(info, q1, q2, key="sym", strict=True):
    """c(q1, q2): the symbol of every class x^(q1) ramified at q1; where φ_q2 = 0 it does not depend on the class"""
    c12 = set(info[q1][key][q2])
    if strict:
        c21 = set(info[q2][key][q1])
        assert len(c12) == len(c21) == 1 and c12 == c21
    return int(any(c12)) if c12 else (0 if key == "sym" else 1)


def predict(a, info, q1, q2, ctrl=None):
    """(dimension of Sel_2, v, c) from the rule; the controls change one ingredient"""
    if ctrl == "W":
        vs, aa = [info[q]["phiw"][:2] for q in (q1, q2)], 2
    elif ctrl == "one":
        vs, aa = [info[q1]["vec"]], a
    else:
        vs, aa = [info[q1]["vec"], info[q2]["vec"]], a
    v = f2_rank(vs)
    if v > 0:
        assert aa == 2
        return {2: 0, 1: 2}[v], v, None
    c = c_value(info, q1, q2, "sym_e" if ctrl == "dE" else "sym", ctrl is None)
    if ctrl == "nc":
        c = 0
    return ((2 if c == 0 else 0) if aa == 0 else (4 if c == 0 else 2)), v, c


def n_list(cell, q1, q2):
    ps = [p for p in cell if p not in (q1, q2)][:12]
    return [ps[0], ps[1], ps[2], ps[3] * ps[4], ps[0] * ps[5], ps[6] * ps[7]]


def bsd_init(d):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    E = pari.ellinit(CURVES[d])
    _bsd.update(pari=pari, E=E, d=d, om=E.omega()[0])


def bsd_values(ms):
    """(m, #Ш, e) with √(dm) L/Ω = 2^e #Ш, from PARI's BSD quotient at the minimal model; (m, 0, None) where L = 0"""
    pari, E, d, om = _bsd["pari"], _bsd["E"], _bsd["d"], _bsd["om"]
    out = []
    for m in ms:
        Em = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, -m))))
        L = pari.ellL1(Em)
        if abs(float(L)) < 1e-20:
            out.append((m, 0, None))
            continue
        sha = L / pari.ellbsd(Em)
        k = int(pari.round(sha))
        ratio = float(pari.sqrt(d * m) * L / om) / k
        e = round(math.log2(ratio))
        assert k > 0 and abs(float(sha) - k) < 1e-6 and abs(ratio - 2 ** e) < 1e-6 * ratio, (m, sha, ratio)
        out.append((m, k, e))
    return out


def bsd_map(d, ms, workers):
    ms = sorted(ms)
    with get_context("spawn").Pool(workers, initializer=bsd_init, initargs=(d,)) as pool:
        parts = pool.map(bsd_values, [ms[i::workers * 8] for i in range(workers * 8)])
    return {m: (k, e) for part in parts for m, k, e in part}


def bsd_step(pari, d, pred, T, Q1, workers):
    ni, s, _, fd, _ = sieve(pari, d, T)
    idx = np.arange(len(fd))
    base = fd & (ni == 2) & (s == 0) & (idx % 8 != 0)
    prs = [p for p in pred if p[1] <= Q1]
    fams = {p: [int(m) for m in idx[base & (idx % p[0] == 0) & (idx % p[1] == 0)]] for p in prs}
    res = bsd_map(d, {m for f in fams.values() for m in f}, workers)
    p0 = [p for p in prs if pred[p][0] == 0]
    p2 = [p for p in prs if pred[p][0] != 0]
    n0, n2 = sum(len(fams[p]) for p in p0), sum(len(fams[p]) for p in p2)
    ok0 = sum(res[m][0] % 2 == 1 and res[m][1] == 3 for p in p0 for m in fams[p])
    ok2 = sum(res[m][0] % 2 == 0 for p in p2 for m in fams[p])
    lz = sum(res[m][0] == 0 for p in p2 for m in fams[p])
    print(f"bsd, d = {d}: pairs q1 < q2 ≤ {Q1}, twists m ≤ {T}: at the {len(p0)} pairs of rank 0, L ≠ 0, #Ш odd and "
          f"√(dm) L/Ω = 8 #Ш at {ok0} of {n0} twists; control, at the {len(p2)} pairs of rank 2 or 4, L = 0 or #Ш "
          f"even at {ok2} of {n2}, L = 0 at {lz}", flush=True)
    assert ok0 == n0 and ok2 == n2 and n0 and n2


def run_d(d, workers, t0, T, Q1):
    Q, Q0 = BOUNDS[d]
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    arith_step(pari, d, Lpol, max(Q, Q0, 1000))
    W, am, a, i_e = base_step(pari, d, a4, a6, Lpol, Lnf, random.Random(1))
    qs_all = inert_primes(pari, d, max(Q, Q0 if a == 2 else 0))
    qs = [q for q in qs_all if q <= Q]
    _, cell = cell_prime_table(pari, E, d, 400)
    cell = sorted(cell)
    mem = 7 * 10 ** 8
    with get_context("spawn").Pool(workers, initializer=init, initargs=(d, mem)) as pool:
        infos = pool.map(q_info, [(q, q <= Q, qs_all) for q in qs_all], chunksize=2)
        info = {i["q"]: i for i in infos}
        v0 = [q for q in qs_all if not any(info[q]["vec"])]
        full = [q for q in qs_all if info[q]["heavy"]]
        print(f"phi, d = {d}: {len(qs_all)} inert q ≤ {max(qs_all)}; φ_q = 0 at {len(v0)}; S^(q) computed at "
              f"{len(full)}: dim S^(q) = dim ker φ_q + 1, and all of S^(q) in ℓ_q where φ_q = 0, at all of them",
              flush=True)
        P = pari.ellrank(E)[3][0]
        in2e = {q: in_power_2(pari, d, P, q) for q in qs_all}
        bad = [q for q in qs_all if (info[q]["phiw"][i_e] == 0) != in2e[q]]
        print(f"257, d = {d}: φ_q(ξ_E) = 0 exactly where P_E ∈ 2E(F_q) at all {len(qs_all)} q, exceptions {bad}",
              flush=True)
        assert not bad
        if d == 163:
            ph = {q: info[q]["phiw"] for q in (3, 5, 7, 11, 13)}
            assert ph[3] == ph[13] and not any(ph[5]) and all(any(ph[q]) for q in (3, 7, 11))
            assert len({ph[3], ph[7], ph[11]}) == 3
            print(f"d = 163: φ_3 = φ_13 = {ph[3]}, φ_5 = {ph[5]}, φ_7 = {ph[7]}, φ_11 = {ph[11]} on the classes of W",
                  flush=True)
        pairs = {(x, y) for x, y in itertools.combinations(qs, 2)}
        if a == 2:
            pairs |= set(itertools.combinations([q for q in v0 if q <= Q0], 2))
        pairs = sorted(pairs)
        pred = {p: predict(a, info, *p) for p in pairs}
        ms = {fund(x * y) for x, y in pairs}
        got, fb1 = ranks(pool, ms)
        bad = [(p, pred[p][0], got[fund(p[0] * p[1])]) for p in pairs
               if pred[p][0] != got[fund(p[0] * p[1])][1] + got[fund(p[0] * p[1])][2]]
        hist = {}
        for p in pairs:
            r = got[fund(p[0] * p[1])]
            key = (pred[p][1], pred[p][2], pred[p][0], r[1] + r[2])
            hist[key] = hist.get(key, 0) + 1
        upto = f" and φ = 0 to {Q0}" if a == 2 else ""
        print(f"check, d = {d}: a = {a}; {len(pairs)} pairs q1 < q2, q ≤ {Q}{upto}; failures {len(bad)}; "
              f"(v, c, predicted, r₂ + s): {sorted(hist.items(), key=str)}; ellrank fallbacks {fb1}", flush=True)
        assert not bad
        r4 = [p for p in pairs if got[fund(p[0] * p[1])][1] + got[fund(p[0] * p[1])][2] == 4]
        hs = {}
        for p in r4:
            hs[got[fund(p[0] * p[1])][2]] = hs.get(got[fund(p[0] * p[1])][2], 0) + 1
        listed = [(*p, got[fund(p[0] * p[1])][2]) for p in r4 if p[1] <= 300]
        print(f"rank 4, d = {d}: {len(r4)} pairs, all with φ = 0 at both primes; by s: {sorted(hs.items())}; "
              f"those with q2 ≤ 300, (q1, q2, s): {listed}", flush=True)
        sym_bad = [p for p in pairs if pred[p][1] == 0 and pred[p][2] is None]
        assert not sym_bad
        npairs = [p for p in pairs if p[1] <= QN] + r4
        jobs = {}
        for p in npairs:
            for n in n_list(cell, *p):
                jobs[(p, n)] = fund(p[0] * p[1] * n)
        got_n, fb2 = ranks(pool, jobs.values())
        badn = [(p, n, pred[p][0], got_n[m]) for (p, n), m in jobs.items() if pred[p][0] != got_n[m][1] + got_n[m][2]]
        print(f"n, d = {d}: {len(jobs)} twists by m = q1 q2 n at {len(npairs)} pairs, n a prime or a product of two "
              f"primes of the cell: same rank as the table, failures {len(badn)}; ellrank fallbacks {fb2}", flush=True)
        assert not badn
        ctrl_rows = []
        for name in ("W", "one", "nc", "dE"):
            use = [p for p in pairs if name in ("W", "one") or pred[p][1] == 0]
            nfail = sum(predict(a, info, *p, ctrl=name)[0] != got[fund(p[0] * p[1])][1] + got[fund(p[0] * p[1])][2]
                        for p in use)
            ctrl_rows.append((name, nfail, len(use)))
        (_, fw, nw), (_, f1, n1), (_, fc, nc), (_, fe, ne) = ctrl_rows
        print(f"controls, d = {d}, failures: v on W {fw} of {nw} pairs, v from φ_q1 only {f1} of {n1}, c ignored {fc} "
              f"of {nc} pairs with v = 0, line of E at d {fe} of {ne}", flush=True)
        assert fc > 0 and (a == 2 or fw > 0 and fe > 0) and (a == 0 or f1 > 0)
    bsd_step(pari, d, pred, T, Q1, workers)
    print(f"d = {d} done, {time.time() - t0:.0f} s", flush=True)


def in_power_2(pari, d, P, q):
    """P_E ∈ 2E(F_q)"""
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[d], q)
    assert int(pari.ellcard(Eq)) == q + 1
    k = 0
    while (q + 1) >> (k + 1) << (k + 1) == q + 1:
        k += 1
    z = pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) >> min(1, k))
    return len(z) == 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--Q", type=int, default=0)
    ap.add_argument("--Q0", type=int, default=-1)
    ap.add_argument("--T", type=int, default=20000)
    ap.add_argument("--Q1", type=int, default=60)
    a = ap.parse_args()
    t0 = time.time()
    for d in a.d:
        if a.Q:
            BOUNDS[d] = (a.Q, a.Q0 if a.Q0 >= 0 else BOUNDS[d][1])
        run_d(d, a.workers, t0, a.T, a.Q1)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
