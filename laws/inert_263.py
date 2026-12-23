"""The base bit κ(q) of law (256) at the five d, its reduction to local conditions, and the candidate laws that fail,
for proofs/inert-263.md.

Let d = 11, 19, 43, 67, 163, K = Q(√−d), E the curve of conductor d² with CM by O_K, L = Q(E[2]) = Q(θ), V = E[2],
P_E a generator of E(Q)/2E(Q), ξ_E its Kummer class, q ∤ 2d a prime inert in K with P_E ∈ 2E(F_q), q* = q or 4q with
−q* fundamental, and E^(−q*) the twist. κ(q) = [s = 2] with s the rank of Ш[2]/2Ш[4] of ellrank at n = 1. The steps:

  data     κ(q) at every such q ≤ qmax, five d. ellrank is called with ellrankinit(E) and, where PARI 2.19.1 raises
           "bug in ellrank" or overflows its stack, directly on the twist; the number of those is printed and none is
           skipped. Checks: r₂ + s = 2 (the 2-Selmer rank of E^(−q*) is 2), s ∈ {0, 2}, and κ equals the κ of the 48
           pairs of (256) at q ≤ 200.
  xi       whether ξ_E, the Kummer class of P_E, is trivial at 2, d and ∞.
  local    the facts of Lemma 2: the cubic of L has one root mod q (Frob_q is a transposition, q = 𝔮₁𝔮₂ with degrees 1
           and 2); ξ_E is a square at 𝔮₁ exactly where P_E ∈ 2E(F_q); E^(−q*) has Kodaira type I₀* at q with c_q = 2.
  sha      Ш¹_S(V) = Ш¹_S(Z/2) = 0 for S = {2, d, q, ∞}: L(S, 2) has rank 7 with 7 nonzero classes of square norm, none
           trivial at 2, d, q, ∞, and no u ≠ 1 in ⟨−1, 2, d, q⟩ has Q(√u) split at 2, d, q, ∞. By Poitou–Tate duality
           Ш²_S(V) = 0, which gives the global lift ρ of Lemma 3. Checked at every q of the data.
  fail     candidate laws, each a function of a Frobenius class at q in a field unramified outside {2, d, ∞}: q mod
           8, 8d, 64d, 8d²; (q mod 8, v₂(q + 1), the 2-divisibility of P_E in E(F_q)); the Legendre symbols at 𝔮₁ of the
           S-units of L({2, d}, 2); the class of 𝔮₁ and 𝔮₂ in the ray class group of L of conductor 2^a d^b ∞; the
           quadratic symbols of F(S, 2), F = L(√ξ_E), at the four primes of F over q. For each, the leave-one-out error
           of the majority vote within its classes (a law has error 0, a guess 0.5), the accuracy of the vote trained
           on the first half of the q on the second half (a law 1, a guess 0.5), and the F₂-linear solve of κ on the
           bits of the last three.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_263.py [--qmax 5000] [--d 11 ...] [--workers 4]
       [--no-fail]
"""

import argparse
import itertools
import math
import random
import time
from collections import Counter, defaultdict
from multiprocessing import get_context

import cypari2

from inert_255_proof import loc_sq
from inert_256_fit import setup
from inert_256_q import fixed_field
from inert_257 import inert_primes, kummer_class
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)
KAPPA256 = {
    11: {13: 1, 19: 0, 29: 0, 41: 1, 61: 1, 73: 1, 127: 1, 167: 0, 193: 0},
    19: {13: 1, 31: 1, 53: 1, 67: 0, 79: 0, 89: 1, 97: 0, 109: 0, 193: 0},
    43: {19: 1, 37: 1, 71: 0, 113: 1, 131: 1, 137: 1, 149: 1, 157: 1, 191: 1, 199: 0},
    67: {11: 1, 41: 0, 79: 0, 97: 0, 113: 1, 137: 1, 179: 1},
    163: {5: 0, 11: 0, 23: 1, 67: 1, 79: 0, 89: 1, 103: 1, 107: 0, 127: 1, 139: 0, 149: 1, 157: 0, 181: 0},
}
_st = {}
PARI = None


def init():
    global PARI
    PARI = cypari2.Pari()
    PARI.allocatemem(10 ** 9)


def state(d):
    if d not in _st:
        pari = PARI
        E = pari.ellinit(CURVES[d])
        _, a4, a6, Lpol = setup(pari, d)
        P = pari.ellrank(E)[3][0]
        L = pari.bnfinit(Lpol, 1)
        assert len(L.bnf_get_cyc()) == 0 and int(pari.bnfcertify(L)) == 1
        _st[d] = dict(E=E, er=pari.ellrankinit(E), P=P, Lpol=Lpol, L=L, b2=int(E[5]))
    return _st[d]


def in_2E(pari, d, P, q):
    """P_E ∈ 2E(F_q): E(F_q) is cyclic of order q + 1, so exactly when (q + 1)/2 kills P_E"""
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[d], q)
    return len(pari.ellmul(Eq, pari.vector(2, [pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) // 2)) == 1


def twist_rank(pari, E, er, q):
    m = q if q % 4 == 3 else 4 * q
    T = pari.ellinit(pari.elltwist(E, -m))
    try:
        r = pari.ellrank([er, T])
        return [int(x) for x in r[:3]], 0, T
    except cypari2.PariError as e:
        if "bug in ellrank" in str(e):
            return [int(x) for x in pari.ellrank(T)[:3]], 1, T
        if "stack overflows" in str(e):
            return [int(x) for x in pari.ellrank(T)[:3]], 2, T
        raise


def xi_square(pari, st, q):
    """whether ξ_E, the class of X(P_E) − θ, is a square at the degree-1 prime of L over q"""
    fac = pari.factormod(st["Lpol"], q)[0]
    degs = [int(pari.poldegree(fac[i])) for i in range(len(fac))]
    f1 = fac[degs.index(1)]
    r = int(pari.lift(-pari.polcoef(f1, 0) / pari.polcoef(f1, 1)))
    P = st["P"]
    X = 36 * P[0] + 3 * st["b2"]
    if int(pari.denominator(X)) % q == 0:
        return True
    v = (int(pari.numerator(X)) * pow(int(pari.denominator(X)), -1, q) - r) % q
    if v:
        return pow(v, (q - 1) // 2, q) == 1
    L = st["L"]
    pr = next(p for p in pari.idealprimedec(L, q) if int(p[3]) == 1)
    z = pari.Mod(X - pari("t"), st["Lpol"])
    k = int(pari.nfeltval(L, z, pr))
    assert k % 2 == 0
    return bool(pari.issquare(pari.nfmodpr(L, pari.lift(z / q ** k), pari.nfmodprinit(L, pr))))


def local_facts(pari, st, d, q, T):
    """one root of the cubic mod q; ξ_E a square at 𝔮₁ iff P_E ∈ 2E(F_q); the type of E^(−q*) at q"""
    fac = pari.factormod(st["Lpol"], q)[0]
    degs = [int(pari.poldegree(fac[i])) for i in range(len(fac))]
    square = xi_square(pari, st, q)
    lr = pari.elllocalred(T, q)
    return sorted(degs) == [1, 2], square == in_2E(pari, d, st["P"], q), int(lr[1]) == -1 and int(lr[3]) == 2


def sha_facts(pari, st, d, q):
    """rank of L(S, 2), the nonzero classes of square norm, those trivial at 2, d, q, ∞, and the u split there"""
    L, Lpol = st["L"], st["Lpol"]
    P = [pr for p in (2, d, q) for pr in pari.idealprimedec(L, p)]
    gens = [pari.lift(pari.nfbasistoalg(L, u)) for u in pari.bnfsunit(L, P)[0]]
    gens += [pari.lift(pari.nfbasistoalg(L, u)) for u in L.bnf_get_fu()] + [pari.lift(L.bnf_get_tu()[1])]
    sel = []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(gens, r):
            u = pari(1)
            for x in sub:
                u = pari.lift(pari.Mod(u * x, Lpol))
            if int(pari.issquare(pari.norm(pari.Mod(u, Lpol)))):
                sel.append(u)
    triv = sum(all(loc_sq(pari, L, u, v) for v in (2, d, q, 0)) for u in sel)
    split = 0
    for r in range(1, 5):
        for sub in itertools.combinations((-1, 2, d, q), r):
            u = math.prod(sub)
            split += u > 0 and all(int(pari.issquare(pari(u) + pari(f"O({v}^10)"))) for v in (2, d, q))
    return len(gens), len(sel), triv, split


def job(args):
    d, qs = args
    st = state(d)
    out = []
    for q in qs:
        r, fb, T = twist_rank(PARI, st["E"], st["er"], q)
        out.append((q, r, fb, local_facts(PARI, st, d, q, T), sha_facts(PARI, st, d, q)))
    return out


def data_step(d, qmax, workers, pool):
    """κ(q) at the inert q ≤ qmax with P_E ∈ 2E(F_q), with the local and sha facts"""
    pari = PARI
    st = state(d)
    xi, _ = kummer_class(pari, d, st["Lpol"])
    triv = {v: bool(loc_sq(pari, st["L"], xi, v)) for v in (2, d, 0)}
    print(f"xi, d = {d}: ξ_E is trivial at 2: {triv[2]}, at {d}: {triv[d]}, at ∞: {triv[0]}", flush=True)
    inert = inert_primes(pari, d, qmax)
    both = Counter((xi_square(pari, st, q), in_2E(pari, d, st["P"], q)) for q in inert)
    assert set(both) <= {(True, True), (False, False)}, both
    qs = [q for q in inert if in_2E(pari, d, st["P"], q)]
    chunks = [(d, qs[i::workers * 6]) for i in range(workers * 6)]
    rows = [x for part in pool.imap_unordered(job, chunks) for x in part]
    rows.sort()
    kap, facts = {}, Counter()
    fb = Counter()
    for q, r, f, loc, sha in rows:
        assert r[1] + r[2] == 2 and r[2] in (0, 2), (d, q, r)
        kap[q] = int(r[2] == 2)
        fb[f] += 1
        facts["one root mod q"] += loc[0]
        facts["ξ square at 𝔮₁ iff P_E ∈ 2E(F_q)"] += loc[1]
        facts["type I₀*, c_q = 2"] += loc[2]
        facts["L(S, 2) of rank 7 with 7 classes of square norm"] += sha[0] == 7 and sha[1] == 7
        facts["no class trivial at 2, d, q, ∞"] += sha[2] == 0
        facts["no u split at 2, d, q, ∞"] += sha[3] == 0
    assert all(v == len(rows) for v in facts.values()), (d, facts)
    assert all(kap[q] == k for q, k in KAPPA256[d].items() if q in kap) and set(KAPPA256[d]) <= set(kap)
    print(f"data, d = {d}: {len(kap)} inert q ≤ {qmax} with P_E ∈ 2E(F_q); κ = 1 at {sum(kap.values())}, κ = 0 at "
          f"{len(kap) - sum(kap.values())}; r₂ + s = 2 and s ∈ {{0, 2}} at all; ellrank direct at {fb[1]} twists "
          f"(bug) and {fb[2]} (stack), none skipped; the {len(KAPPA256[d])} κ of (256) at q ≤ 200 agree", flush=True)
    print(f"kappa, d = {d}: κ = 1 at q = {[q for q in sorted(kap) if kap[q]]}", flush=True)
    print(f"kappa, d = {d}: κ = 0 at q = {[q for q in sorted(kap) if not kap[q]]}", flush=True)
    print(f"local, d = {d}: at all {len(inert)} inert q ≤ {qmax}, ξ_E is a square at 𝔮₁ exactly where P_E ∈ 2E(F_q), "
          f"{len(rows)} of them; at those {len(rows)}: one root of the cubic mod q and "
          f"E^(−q*) of type I₀* with c_q = 2", flush=True)
    print(f"sha, d = {d}: at all {len(rows)}: L(S, 2) has rank 7 with 7 nonzero classes of square norm, none trivial "
          f"at 2, d, q, ∞, and no u ≠ 1 of ⟨−1, 2, d, q⟩ is split there; so Ш¹_S(V) = Ш¹_S(Z/2) = 0", flush=True)
    return kap


def levels(pari, d, P, qs):
    """(v₂(q + 1), the exponent k with P_E ∈ 2^k E(F_q) and k ≤ v₂(q + 1))"""
    out = {}
    for q in qs:
        n, v = q + 1, 0
        while n % 2 == 0:
            n //= 2
            v += 1
        if int(pari.denominator(P[0])) % q == 0:
            out[q] = (v, v)
            continue
        Eq = pari.ellinit(CURVES[d], q)
        Q = pari.ellmul(Eq, pari.vector(2, [pari.Mod(P[0], q), pari.Mod(P[1], q)]), n)
        o = 0
        while len(Q) != 1:
            Q = pari.ellmul(Eq, Q, 2)
            o += 1
        out[q] = (v, v - o)
    return out


def loo_error(keys, y):
    """leave-one-out error of the majority vote of the other members of the class; 0.5 for a singleton or a tie"""
    cl = defaultdict(list)
    for k, v in zip(keys, y):
        cl[k].append(v)
    err = 0.0
    for k, v in zip(keys, y):
        ones = sum(cl[k]) - v
        n = len(cl[k]) - 1
        err += 0.5 if n == 0 or 2 * ones == n else float((ones * 2 > n) != bool(v))
    return err / len(y), len(cl)


def holdout(keys, y):
    """train the majority vote on the first half of the q, predict the second: (correct, predicted, size)"""
    h = len(y) // 2
    cl = defaultdict(list)
    for k, v in zip(keys[:h], y[:h]):
        cl[k].append(v)
    pred = [(2 * sum(cl[k]) > len(cl[k])) == bool(v) for k, v in zip(keys[h:], y[h:]) if cl.get(k)
            and 2 * sum(cl[k]) != len(cl[k])]
    return sum(pred), len(pred), len(y) - h


def f2_consistent(rows, rhs):
    """whether the system rows · x = rhs has a solution over F₂"""
    n = len(rows[0])
    piv = {}
    for r, y in zip(rows, rhs):
        v = int("".join(map(str, r)) + str(y), 2)
        for bit in range(n, 0, -1):
            if (v >> bit) & 1:
                if bit in piv:
                    v ^= piv[bit]
                else:
                    piv[bit] = v
                    break
        else:
            if v & 1:
                return False
    return True


def leg_bit(a, q):
    return int(pow(int(a) % q, (q - 1) // 2, q) != 1)


def sunits(pari, B, d):
    S = [pr for p in (2, d) for pr in pari.idealprimedec(B, p)]
    g = [pari.nfbasistoalg(B, u) for u in pari.bnfsunit(B, S)[0]]
    g += [pari.nfbasistoalg(B, u) for u in B.bnf_get_fu()] + [pari.nfbasistoalg(B, B.bnf_get_tu()[1])]
    return g


def ray_classes(pari, L, qs, a, b, d, k):
    bnr = pari.bnrinit(L, [pari(2) ** a * pari(d) ** b, [1]], 1)
    out = {}
    for q in qs:
        prs = sorted(pari.idealprimedec(L, q), key=lambda p: int(p[3]))
        out[q] = tuple(tuple(int(x) % k for x in pari.bnrisprincipal(bnr, p, 0)) for p in prs)
    return [int(c) for c in bnr[4][1]], out


def fail_step(d, kap):
    """the candidate laws, by leave-one-out error and F₂-linear fit"""
    pari = PARI
    st = state(d)
    qs = sorted(kap)
    y = [kap[q] for q in qs]
    lv = levels(pari, d, st["P"], qs)
    res = []

    def add(name, keys):
        err, ncl = loo_error(keys, y)
        res.append((name, ncl, err, holdout(keys, y)))

    for mod, tag in ((8, "8"), (8 * d, "8d"), (64 * d, "64d"), (8 * d * d, "8d²")):
        add(f"q mod {tag}", [q % mod for q in qs])
    add("(q mod 8, v₂(q + 1), level of P_E)", [(q % 8,) + lv[q] for q in qs])
    Lg = [pari.lift(g) for g in sunits(pari, st["L"], d)]
    Lbits = {}
    for q in qs:
        fac = pari.factormod(st["Lpol"], q)[0]
        f1 = next(fac[i] for i in range(len(fac)) if int(pari.poldegree(fac[i])) == 1)
        r = int(pari.lift(-pari.polcoef(f1, 0) / pari.polcoef(f1, 1)))
        Lbits[q] = [leg_bit(int(pari.lift(pari.subst(g, "t", pari.Mod(r, q)))), q) for g in Lg]
    add("Legendre bits at 𝔮₁ of L({2, d}, 2), q mod 8, level", [(tuple(Lbits[q]), q % 8, lv[q]) for q in qs])
    for (a, b, k) in ((5, 1, 2), (6, 2, 2), (4, 1, 4), (5, 1, 10 ** 9)):
        cyc, cl = ray_classes(pari, st["L"], qs, a, b, d, k)
        add(f"class of 𝔮₁, 𝔮₂ in Cl_(2^{a} {d}^{b} ∞)(L) mod {k if k < 10 ** 9 else 'full'}", [cl[q] for q in qs])
        add("class of 𝔮₁ alone, same", [cl[q][0] for q in qs])
    D = fixed_field(pari, d)
    F = D["F"]
    Fg = sunits(pari, F, d)
    Fbits = {}
    for q in qs:
        prs = sorted(pari.idealprimedec(F, q), key=lambda p: int(p[3]))
        Fbits[q] = [[int(not pari.issquare(pari.nfmodpr(F, g, pari.nfmodprinit(F, p)))) for g in Fg] for p in prs]
    def canon(q):
        a, b, c, e = Fbits[q]
        return min((tuple(a), tuple(b), tuple(c), tuple(e)), (tuple(b), tuple(a), tuple(e), tuple(c)),
                   (tuple(a), tuple(b), tuple(e), tuple(c)), (tuple(b), tuple(a), tuple(c), tuple(e)))
    add("quadratic symbols of F(S, 2) at the four primes of F over q", [canon(q) for q in qs])

    def onehot(vals):
        return [[int(v == k) for k in sorted(set(vals))] for v in vals]

    q16, lvh = onehot([q % 16 for q in qs]), onehot([lv[q] for q in qs])
    lin = {}
    for name, rows in (("L bits, q mod 16, level", [Lbits[q] + q16[i] + lvh[i] for i, q in enumerate(qs)]),
                       ("F bits at 4 primes, q mod 16, level",
                        [sum(Fbits[q], []) + q16[i] + lvh[i] for i, q in enumerate(qs)]),
                       ("F bits, L bits, q mod 16, level", [sum(Fbits[q], []) + Lbits[q] + q16[i] + lvh[i]
                                                           for i, q in enumerate(qs)])):
        n = len(rows[0]) + 1
        lin[name] = (n, f2_consistent([r + [1] for r in rows], y) if n < len(qs) else None)
    rng = random.Random(1)
    null = []
    for _ in range(50):
        yy = y[:]
        rng.shuffle(yy)
        null.append(loo_error([q % (8 * d) for q in qs], yy)[0])
    for name, ncl, err, (ok, n, size) in res:
        print(f"fail, d = {d}: {name}: {ncl} classes, leave-one-out error {err:.3f}, hold-out (train on the first "
              f"{len(y) - size} q) {ok} of {n} predicted right, of {size}", flush=True)
    for name, (n, ok) in lin.items():
        shown = "not tested, more unknowns than q" if ok is None else ok
        print(f"fail, d = {d}: F₂-linear fit of κ on {name} ({n} unknowns, {len(qs)} q): solvable {shown}", flush=True)
    print(f"fail, d = {d}: control, κ shuffled, q mod 8d: leave-one-out error {sum(null) / len(null):.3f}", flush=True)
    return (min(e for _, _, e, _ in res), max((h[0] / h[1] for *_, h in res if h[1] >= 20), default=float("nan")),
            any(ok for _, ok in lin.values() if ok is not None))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--qmax", type=int, default=5000)
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--no-fail", dest="fail", action="store_false")
    a = ap.parse_args()
    t0 = time.time()
    init()
    tot = Counter()
    kaps = {}
    with get_context("spawn").Pool(a.workers, initializer=init) as pool:
        for d in a.d:
            kaps[d] = data_step(d, a.qmax, a.workers, pool)
            tot["pairs"] += len(kaps[d])
            tot["kappa1"] += sum(kaps[d].values())
            print(f"  d = {d} done, {time.time() - t0:.0f} s", flush=True)
    print(f"total: {tot['pairs']} pairs (d, q), κ = 1 at {tot['kappa1']}; every check passed; {time.time() - t0:.0f} s")
    if a.fail:
        best = {}
        for d in a.d:
            best[d] = fail_step(d, kaps[d])
        print("fail: the least leave-one-out error over the candidate laws, by d: "
              + ", ".join(f"{d}: {e:.3f}" for d, (e, _, _) in best.items())
              + "; the best hold-out accuracy among the candidates that predict at least 20: "
              + ", ".join(f"{d}: {h:.3f}" for d, (_, h, _) in best.items())
              + "; an F₂-linear fit exists at: " + str([d for d, (_, _, ok) in best.items() if ok])
              + f"; {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
