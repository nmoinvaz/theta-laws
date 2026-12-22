"""Law (257): which inert primes q give the q-family a 2-Selmer group of rank 2, at the five d of (190).

Let d = 11, 19, 43, 67, 163, K = Q(√−d), E the curve of conductor d² with CM by O_K, L = Q(E[2]) the cubic field of
discriminant −4d, V = E[2], P_E a point of E(Q) outside 2E(Q), and q ∤ 2d a prime inert in K. The family of q is the
set of D = −m with m = q n or 4 q n, n odd and squarefree, every prime of n inert in L. The claim, proved in
proofs/inert-257.md: Sel_2(E^(D)) is one group of rank 2 for every D of the family if P_E ∈ 2E(F_q), and 0 if not. The
steps:

  arith    q inert in K means Frob_q is a transposition of V, so q = 𝔮₁𝔮₂ in L with degrees 1 and 2. A prime p ∤ 2d
           with Frob_p a 3-cycle is inert in L, and H¹(Q_p, V) = 0. Gal(M/Q) = S₃ for the closure M of L, and K is none
           of Q(i), Q(√2), Q(√−2), so M ∩ Q(ζ₈) = Q: every class mod 8 holds primes inert in L, listed.
  base     H¹(G_{2,d}, V) is the 3 nonzero classes of L({2, d}, 2) with square norm, the class group of L certified.
           The image of E^(D)(Q₂)/2 for D in each of the four classes at 2 is the image of E(Q₂)/2, one line. At d the
           image is that of E, as D is a square there. In each class the classes of H¹(G_{2,d}, V) in both are the
           one class ξ_E, the Kummer class of P_E. So Sel_2(E) = ⟨ξ_E⟩, and A_c = ⟨ξ_E⟩ in all four classes c.
  local    at q the image of E^(D)(Q_q)/2 is one line, the same for D = q u and D = q ε u, and not the unramified line
           of E. ξ_E vanishes at q exactly when P_E ∈ 2E(F_q), which is the Legendre symbol of ξ_E at 𝔮₁.
  group    Sel_2 of the family at (d, q) from the local images at 2, d, q, ∞, in the eight classes of D, for q ≤ 100.
  frob     Ω = {R : 2R = P_E} is a torsor under V and Gal(N/Q) = V ⋊ S₃ = S₄ for N = M(Ω), since ξ_E ≠ 0 and
           H¹(S₃, V) = 0. Frob_q is odd: a transposition (a fixed point of Ω, P_E ∈ 2E(F_q)) or a 4-cycle. The
           quartic of the x(R) has a root mod q exactly then.
  check    ellrank at the twist by −q or −4q for every inert q ≤ X: r₂ + s = 2 where P_E ∈ 2E(F_q), 0 elsewhere. Also
           at the twists by q p and 4 q p, p a prime of n, for q ≤ 100.
  bsd      at every inert q ≤ Q0 and every twist of its family with m ≤ T, √(dm) L(E^(D), 1)/Ω = 4 #Ш, with #Ш PARI's
           BSD quotient and Ω the real period of E. Where P_E ∉ 2E(F_q), Sel_2 = 0, so L ≠ 0 and #Ш is odd at every
           twist (the corollary); where P_E ∈ 2E(F_q), L = 0 or 4 | #Ш, the control.
controls: the rule with 4E(F_q) in place of 2E(F_q) fails at the q ≡ 3 (mod 4) with P_E ∈ 2E(F_q) − 4E(F_q); with D
a nonsquare at d the group A_c is not ⟨ξ_E⟩ at d = 11, 19, 67, so the class at d matters.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_257.py [--X 5000] [--T 20000] [--Q0 60]
       [--workers 4]
"""

import argparse
import random
import time
from multiprocessing import get_context

import cypari2

from inert_255_proof import in_span
from inert_256_fit import _which_job, cell_prime_table, h1_classes, same_class, setup
from inert_256_fit import local_image as local_image_at
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)
CLASSES = {"m ≡ 3": -3, "m ≡ 7": -7, "m = 4n, n ≡ 1": -4, "m = 4n, n ≡ 5": -20}
_st = {}


def inert_primes(pari, d, top):
    return [int(q) for q in pari(f"primes([3, {top}])") if int(q) != d and int(pari.kronecker(-d, int(q))) == -1]


def arith_step(pari, d, Lpol, X):
    Lnf = pari.nfinit(Lpol)
    assert int(pari.nfdisc(Lpol)) == -4 * d and list(pari.polgalois(Lpol))[:2] == [6, -1]
    assert d not in (1, 2) and int(pari.isfundamental(-d))
    qs = inert_primes(pari, d, X)
    types = {tuple(sorted((int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(Lnf, q))) for q in qs}
    assert types == {((1, 1), (1, 2))}
    reps = {}
    for p in pari("primes([3, 20000])"):
        p = int(p)
        if p != d and [(int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(Lnf, p)] == [(1, 3)]:
            reps.setdefault(p % 8, p)
    assert sorted(reps) == [1, 3, 5, 7]
    print(f"arith, d = {d}: disc L = {-4 * d}, Gal = S₃; every inert q in [3, {X}] is 𝔮₁𝔮₂ in L with degrees 1, 2 "
          f"({len(qs)} primes); K is none of Q(i), Q(√2), Q(√−2); least prime inert in L by "
          f"class mod 8: {dict(sorted(reps.items()))}", flush=True)
    return Lnf


def kummer_class(pari, d, Lpol):
    E = pari.ellinit(CURVES[d])
    P = pari.ellrank(E)
    assert [int(P[0]), int(P[1])] == [1, 1] and int(P[2]) == 0
    x = P[3][0][0]
    X = 36 * x + 3 * E[5]
    return pari.lift(pari.Mod(pari.denominator(X) * (X - pari("t")), Lpol)), P[3][0]


def base_step(pari, d, a4, a6, Lpol, Lnf):
    L, gens, small = h1_classes(pari, Lpol, (2, d))
    assert len(small) == 3 and int(pari.bnfcertify(L)) == 1 and len(L.bnf_get_cyc()) == 0
    rng = random.Random(1)
    lines = {name: local_image_at(pari, L, a4, a6, D, 2, rng) for name, D in CLASSES.items()}
    line_e = local_image_at(pari, L, a4, a6, 1, 2, rng)
    at_d = local_image_at(pari, L, a4, a6, 1, d, rng)
    xi, _ = kummer_class(pari, d, Lpol)
    assert int(pari.issquare(pari.norm(pari.Mod(xi, Lpol))))
    idx = [i for i, s in enumerate(small) if same_class(pari, Lnf, xi, s)]
    assert len(idx) == 1
    out = {}
    for name, ln in lines.items():
        assert len(ln) == 1 and len(line_e) == 1 and all(in_span(pari, L, line_e, g, 2) for g in ln)
        out[name] = [i for i, u in enumerate(small) if in_span(pari, L, ln, u, 2) and in_span(pari, L, at_d, u, d)]
        assert out[name] == idx
    assert len(at_d) == 1
    nonsq = local_image_at(pari, L, a4, a6, -1, d, rng)
    ctrl = [i for i, u in enumerate(small) if in_span(pari, L, line_e, u, 2) and in_span(pari, L, nonsq, u, d)]
    print(f"base, d = {d}: H¹(G_{{2,{d}}}, V) has {len(small)} nonzero classes, class group of L certified trivial; "
          f"image at 2 of dimension 1 in all four classes, the line of E in each; at {d} of dimension {len(at_d)}; "
          f"A_c = class {idx} = ξ_E in all four; control: D a nonsquare at {d} gives A = classes {ctrl}", flush=True)
    assert ctrl != idx or d in (43, 163)
    return L, small, idx[0]


def local_step(pari, d, a4, a6, L, q, rng):
    """the line at q of E^(D) for D = q, q ε: dimension 1, equal, and not the unramified line of E"""
    eps = next(a for a in range(2, q) if int(pari.kronecker(a, q)) == -1)
    ur = local_image_at(pari, L, a4, a6, 1, q, rng)
    ur2 = local_image_at(pari, L, a4, a6, eps, q, rng)
    l1 = local_image_at(pari, L, a4, a6, q, q, rng)
    l2 = local_image_at(pari, L, a4, a6, q * eps, q, rng)
    assert len(ur) == len(ur2) == len(l1) == len(l2) == 1
    assert all(in_span(pari, L, ur, g, q) for g in ur2) and all(in_span(pari, L, l1, g, q) for g in l2)
    assert not any(in_span(pari, L, ur, g, q) for g in l1)


def local_check(pari, d, a4, a6, L, X):
    rng = random.Random(1)
    qs = inert_primes(pari, d, X)
    for q in qs:
        local_step(pari, d, a4, a6, L, q, rng)
    print(f"local, d = {d}: at the {len(qs)} inert q ≤ {X}, the image of E^(D)(Q_q)/2 is one line for D = q and "
          f"q ε, the same line, and not the unramified line of E", flush=True)


def init(d):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    E = pari.ellinit(CURVES[d])
    P = pari.ellrank(E)[3][0]
    _st.update(pari=pari, E=E, er=pari.ellrankinit(E), P=P, d=d)


def in_power(q, j):
    """P_E ∈ 2^j E(F_q): the 2-part of E(F_q) of order q+1 is cyclic as Frob_q is a transposition of V"""
    pari, P = _st["pari"], _st["P"]
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[_st["d"]], q)
    assert int(pari.ellcard(Eq)) == q + 1
    k = 0
    while (q + 1) >> (k + 1) << (k + 1) == q + 1:
        k += 1
    z = pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) >> min(j, k))
    return len(z) == 1


def selmer_rank(m):
    pari, E, er = _st["pari"], _st["E"], _st["er"]
    try:
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
    except cypari2.PariError:
        try:
            r = pari.ellrank(pari.ellinit(pari.elltwist(E, -m)))
        except cypari2.PariError as e:
            raise RuntimeError(f"ellrank at m = {m}: {e}") from None
    return int(r[1]) + int(r[2])


def job_one(q):
    m = q if q % 4 == 3 else 4 * q
    return q, in_power(q, 1), in_power(q, 2), selmer_rank(m)


def job_two(args):
    q, n = args
    m = q * n if q * n % 4 == 3 else 4 * q * n
    return q, n, selmer_rank(m)


def rule_check(pari, d, qs, cell, workers):
    with get_context("spawn").Pool(workers, initializer=init, initargs=(d,)) as pool:
        one = pool.map(job_one, qs, chunksize=8)
        small = [q for q in qs if q <= 100]
        jobs = []
        for q in small:
            ps = [p for p in sorted(cell) if p != q and p < 120]
            ns = ps + [ps[i] * ps[i + 3] for i in range(0, len(ps) - 3, 2)]
            jobs += [(q, n) for n in ns if int(pari.isfundamental(-(q * n if q * n % 4 == 3 else 4 * q * n)))]
        two = pool.map(job_two, jobs, chunksize=8)
    r2 = {q: (a, b, s) for q, a, b, s in one}
    bad = [q for q, (a, b, s) in r2.items() if s != (2 if a else 0)]
    ctrl = [q for q, (a, b, s) in r2.items() if s != (2 if b else 0)]
    bad2 = [(q, n) for q, n, s in two if s != (2 if r2[q][0] else 0)]
    n2 = sum(a for a, b, s in r2.values())
    print(f"check, d = {d}: {len(qs)} inert q ≤ {max(qs)}, twist by −q or −4q: Selmer rank 2 at {n2}, all with "
          f"P_E ∈ 2E(F_q), 0 at the other {len(qs) - n2}, exceptions {bad}; {len(two)} twists by −qn, −4qn with n "
          f"a prime or product of two primes of the cell, q ≤ 100, same rank as at n = 1, exceptions {bad2}",
          flush=True)
    print(f"control, d = {d}: the rule with 4E(F_q) fails at {len(ctrl)} of the {len(qs)} q, all ≡ 3 (mod 4): "
          f"{all(q % 4 == 3 for q in ctrl)}; with 2E(F_q) it fails at {len(bad)}", flush=True)
    assert not bad and not bad2 and ctrl and all(q % 4 == 3 for q in ctrl)
    return {q: a for q, (a, b, s) in r2.items()}


_bsd = {}


def bsd_init(d):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    E = pari.ellinit(CURVES[d])
    _bsd.update(pari=pari, E=E, d=d, om=E.omega()[0])


def bsd_job(ms):
    pari, E, d, om = _bsd["pari"], _bsd["E"], _bsd["d"], _bsd["om"]
    out = []
    for m in ms:
        Em = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, -m))))
        L = pari.ellL1(Em)
        sha = L / pari.ellbsd(Em)
        ratio = pari.sqrt(d * m) * L / om
        k, r = int(pari.round(sha)), int(pari.round(ratio))
        assert abs(float(sha) - k) < 1e-6 and abs(float(ratio) - r) < 1e-6 and r == 4 * k, (m, sha, ratio)
        out.append((m, k))
    return out


def v2(x):
    return (x & -x).bit_length() - 1


def bsd_step(pari, d, in2e, T, Q0, workers):
    import numpy as np
    from inert_sha import sieve
    ni, s, _, fund, _ = sieve(pari, d, T)
    idx = np.arange(len(fund))
    base = fund & (ni + s == 1)
    qs = [q for q in sorted(in2e) if q <= Q0]
    fams = {q: [int(m) for m in idx[base & (idx % q == 0)]] for q in qs}
    allm = sorted(m for f in fams.values() for m in f)
    with get_context("spawn").Pool(workers, initializer=bsd_init, initargs=(d,)) as pool:
        parts = pool.map(bsd_job, [allm[i::workers * 8] for i in range(workers * 8)])
    sha = dict(x for part in parts for x in part)
    q0, q2 = [q for q in qs if not in2e[q]], [q for q in qs if in2e[q]]
    n0, n2 = sum(len(fams[q]) for q in q0), sum(len(fams[q]) for q in q2)
    odd0 = sum(sha[m] % 2 == 1 for q in q0 for m in fams[q])
    hi2 = sum(sha[m] == 0 or v2(sha[m]) >= 2 for q in q2 for m in fams[q])
    lz2 = sum(sha[m] == 0 for q in q2 for m in fams[q])
    print(f"bsd, d = {d}: √(dm) L/Ω = 4 #Ш at all {n0 + n2} twists with m ≤ {T} of the families of the inert q ≤ {Q0}; "
          f"at the q with P_E ∉ 2E(F_q), {q0}, L ≠ 0 and #Ш odd at {odd0} of {n0}; control, at the q with "
          f"P_E ∈ 2E(F_q), {q2}, L = 0 or 4 | #Ш at {hi2} of {n2}, L = 0 at {lz2}", flush=True)
    assert odd0 == n0 and hi2 == n2 and n0 and n2


def frobenius_step(pari, d, a4, a6, in2e):
    """Gal(N/Q) = S₄ on Ω = {R : 2R = P_E}, and Frob_q is a transposition exactly where P_E ∈ 2E(F_q)"""
    E = pari.ellinit(CURVES[d])
    xp = 36 * pari.ellrank(E)[3][0][0] + 3 * E[5]
    X = pari("X")
    G = X ** 4 - 2 * a4 * X ** 2 - 8 * a6 * X + a4 ** 2 - 4 * xp * (X ** 3 + a4 * X + a6)
    g = pari.denominator(pari.content(G)) * G
    gal = [int(x) for x in pari.polgalois(g)[:2]]
    assert gal == [24, -1]
    disc = int(pari.poldisc(g)) * int(pari.polcoef(g, 4))
    first = {}
    bad, used = [], 0
    for q, yes in sorted(in2e.items()):
        if disc % q == 0:
            continue
        used += 1
        degs = sorted(int(pari.poldegree(f)) for f in pari.factormod(g, q)[0])
        assert degs in ([1, 1, 2], [4])
        bad.append(q) if (degs == [1, 1, 2]) != yes else first.setdefault(tuple(degs), q)
    print(f"frobenius, d = {d}: the quartic G of the x(R), 2R = P_E, has group S₄; at the {used} inert q ≤ {max(in2e)} "
          f"not dividing its discriminant, pattern 1 + 1 + 2 where P_E ∈ 2E(F_q) and 4 where not, exceptions {bad}; "
          f"least q: {first}", flush=True)
    assert not bad and len(first) == 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, default=5000)
    ap.add_argument("--T", type=int, default=20000)
    ap.add_argument("--Q0", type=int, default=60)
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    t0 = time.time()
    for d in DS:
        E, a4, a6, Lpol = setup(pari, d)
        pari.setrand(1)
        Lnf = arith_step(pari, d, Lpol, a.X)
        L, small, i_e = base_step(pari, d, a4, a6, Lpol, Lnf)
        local_check(pari, d, a4, a6, L, 100)
        _, cell = cell_prime_table(pari, E, d, 200)
        in2e = rule_check(pari, d, inert_primes(pari, d, a.X), cell, a.workers)
        frobenius_step(pari, d, a4, a6, in2e)
        bsd_step(pari, d, in2e, a.T, a.Q0, a.workers)
        print(f"d = {d} done, {time.time() - t0:.0f} s", flush=True)
    with get_context("spawn").Pool(a.workers) as pool:
        rows = pool.map(_which_job, [(d, q) for d in DS for q in inert_primes(pari, d, 100)])
    bad = [(d, q) for d, q, ncl, dims, same, C, in2e in rows if not same or dims != ([3] if in2e else [0])]
    print(f"group: at {len(rows)} pairs (d, q) with q ≤ 100, the Selmer group from the local images at 2, d, q is one "
          f"group in all eight classes, with 3 nonzero classes where P_E ∈ 2E(F_q) and 0 elsewhere: exceptions {bad}",
          flush=True)
    assert not bad
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
