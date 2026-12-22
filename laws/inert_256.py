"""Law (256): the 4-part of Ш on the twists by one inert prime q, at the five pairs (d, q) of POLS.

The family is every fundamental −m with m = qn or 4qn, d ∤ m and every odd prime of n in the cell of (255), so that
I(m) = 1, from q, and s(m) = 0. With s = ellrank's rank of Ш[2]/2Ш[4] and n(m) the number of primes p | n at which
P_{d,q} is a product of two sextics mod p, (256) reads: the 2-Selmer group is (Z/2)² and [s = 2] ≡ κ + n(m) (mod 2).
P_{d,q} was solved over F₂ from s at the twists with n prime and m ≤ 100,000, as inert_cassels.py solves P_d for
(255), and reduced by polredabs.

  ranks    at each d and inert q < 60, the 2-Selmer rank r₂ + s at the first 24 twists of the family: 0 or 2, one value
           for each q.
  rule     (257) at every inert q ≤ Q: the twist by −q or −4q has 2-Selmer rank r₂ + s = 2 where the generator P_E of
           E(Q) lies in 2E(F_q), and 0 elsewhere; control: the rule with 4E(F_q) fails.
  field    P_{d,q} is irreducible and holds a sextic field that holds L = Q(E[2]).
  check    ellrank at every twist of the family with m ≤ X: r₂ + s = 2, and one κ in each of the eight classes of m at
           2 and of −n at q.
  sha      #Ш from PARI's BSD quotient L(E', 1)/ellbsd(E') at the twists with m ≤ T: v₂(#Ш) = 2 where s = 2, and
           L = 0 or v₂(#Ш) ≥ 4 where s = 0.
  control  the count with the polynomial of another pair, or with P_d of (255), in place of P_{d,q}.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256.py [--X 2000000] [--T 10000] [--Q 1500]
"""

import argparse
import time
from collections import Counter
from multiprocessing import get_context

from inert_cassels import P_D
from inert_weighted import CURVES

POLS = {
    (11, 13): "x^12 - 6*x^11 - 3*x^10 + 70*x^9 - 17*x^8 - 418*x^7 + 103*x^6 + 1514*x^5 + 2512*x^4 - 8208*x^3"
              " - 13620*x^2 + 18072*x - 3964",
    (19, 13): "x^12 - 4*x^11 + 7*x^10 - 18*x^9 + 33*x^8 - 40*x^7 + 81*x^6 - 70*x^5 + 42*x^4 - 92*x^3 + 68*x^2"
              " + 136*x + 104",
    (43, 19): "x^12 - 4*x^11 + 21*x^10 - 54*x^9 + 145*x^8 - 252*x^7 + 463*x^6 - 512*x^5 + 850*x^4 - 404*x^3"
              " + 940*x^2 - 48*x + 472",
    (67, 11): "x^12 - 4*x^11 - 2*x^10 - 2*x^9 + 9*x^8 - 22*x^7 + 174*x^6 + 552*x^5 + 561*x^4 + 326*x^3 - 46*x^2"
              " + 14*x + 1",
    (163, 5): "x^12 - 2*x^11 - 24*x^10 - 2*x^9 - 11*x^8 + 44*x^7 + 2240*x^6 - 2668*x^5 - 5527*x^4 + 5906*x^3"
              " + 1586*x^2 - 274*x + 81",
}
KAPPA = {(11, 13): 1, (19, 13): 1, (43, 19): 1, (67, 11): 1, (163, 5): 0}
PAIRS = list(POLS)

_st = {}


def init(d, q, sha):
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    E = pari.ellinit(CURVES[d])
    others = [pari(POLS[k]) for k in PAIRS if k != (d, q)]
    if d in P_D:
        others.append(pari(P_D[d]))
    _st.update(pari=pari, E=E, e=pari.ellrankinit(E), P=pari(POLS[(d, q)]), others=others, q=q, sha=sha)


def sextics(pari, P, n):
    return sum(sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0]) == [6, 6] for p in pari.factor(n)[0])


def work(ms):
    pari, E, e, q = _st["pari"], _st["E"], _st["e"], _st["q"]
    out = []
    for m in ms:
        n = (m if m % 2 else m // 4) // q
        k = sextics(pari, _st["P"], n)
        ko = [sextics(pari, P, n) for P in _st["others"]]
        Et = pari.ellinit(pari.elltwist(E, -m))
        r = pari.ellrank([e, Et])
        sha = None
        if m <= _st["sha"]:
            Em = pari.ellinit(pari.ellminimalmodel(Et))
            v = pari.ellL1(Em) / pari.ellbsd(Em)
            sha = int(pari.round(v))
            assert abs(float(v) - sha) < 1e-6, (m, v)
        cls = (("m", m % 8) if m % 2 else ("4n", m // 4 % 8), int(pari.kronecker(-n, q)))
        out.append((m, int(r[0]), int(r[1]), int(r[2]), k, ko, sha, cls))
    return out


def v2(x):
    return (x & -x).bit_length() - 1


def run(d, q, X, T, workers):
    import cypari2
    import numpy as np
    from inert_sha import sieve
    pari = cypari2.Pari()
    assert pari.kronecker(-d, q) == -1
    t0 = time.time()
    ni, s, w, fund, cls = sieve(pari, d, X)
    idx = np.arange(len(fund))
    fam = [int(m) for m in idx[fund & (ni + s == 1) & (idx % q == 0)]]
    chunks = [fam[i::workers * 8] for i in range(workers * 8)]
    res = []
    with get_context("spawn").Pool(workers, initializer=init, initargs=(d, q, T)) as pool:
        for part in pool.imap_unordered(work, chunks):
            res.extend(part)
    res.sort()
    kap = KAPPA[(d, q)]
    sel = Counter(r2 + sv for _, _, r2, sv, *_ in res)
    bycls = {}
    for m, r1, r2, sv, k, ko, sha, c in res:
        bycls.setdefault(c, Counter())[((sv == 2) + k) % 2] += 1
    ok = all(((sv == 2) + k) % 2 == kap for _, _, _, sv, k, *_ in res)
    tab = Counter(((k + kap + 1) % 2, r1, r2, sv) for _, r1, r2, sv, k, *_ in res)
    print(f"check, d = {d}, q = {q}: {len(res)} twists with m ≤ {X}, {time.time() - t0:.0f} s; r₂ + s: {dict(sel)}; "
          f"{len(bycls)} classes at 2 and q, κ = {kap} in each: "
          f"{all(set(c) == {kap} for c in bycls.values())}; [s = 2] ≡ κ + n(m) at every twist: {ok}", flush=True)
    for (nd, r1, r2, sv), v in sorted(tab.items()):
        print(f"  κ + n(m) {'odd' if nd else 'even'}, ellrank [{r1}, {r2}, {sv}]: {v}", flush=True)
    assert len(bycls) == 8 and ok and set(sel) == {2}
    sh = [(sv, sha) for _, _, _, sv, _, _, sha, _ in res if sha is not None]
    good2 = sum(sv == 2 and sha > 0 and v2(sha) == 2 for sv, sha in sh)
    good0 = sum(sv == 0 and (sha == 0 or v2(sha) >= 4) for sv, sha in sh)
    n2 = sum(sv == 2 for sv, _ in sh)
    zero = sum(sv == 0 and sha == 0 for sv, sha in sh)
    print(f"sha, d = {d}, q = {q}: {len(sh)} twists with m ≤ {T}; v₂(#Ш) = 2 at {good2} of the {n2} with s = 2; "
          f"L = 0 or v₂(#Ш) ≥ 4 at {good0} of the {len(sh) - n2} with s = 0, L = 0 at {zero}", flush=True)
    assert good2 == n2 and good0 == len(sh) - n2
    names = [f"({a}, {b})" for a, b in PAIRS if (a, b) != (d, q)] + ([f"P_{d} of (255)"] if d in P_D else [])
    for j, name in enumerate(names):
        hit = sum(((sv == 2) + ko[j]) % 2 == kap for _, _, _, sv, _, ko, _, _ in res)
        print(f"control, d = {d}, q = {q}: the count with the polynomial of {name}: {hit} of {len(res)}", flush=True)


def ranks(d):
    import cypari2
    import numpy as np
    from inert_sha import sieve
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    E = pari.ellinit(CURVES[d])
    e = pari.ellrankinit(E)
    ni, s, w, fund, cls = sieve(pari, d, 40000)
    idx = np.arange(len(fund))
    out = {}
    for q in [int(q) for q in pari.primes(17)[1:] if int(q) < 60 and pari.kronecker(-d, q) == -1]:
        fam = [int(m) for m in idx[fund & (ni + s == 1) & (idx % q == 0)]][:24]
        r = Counter(int(t[1]) + int(t[2]) for t in (pari.ellrank([e, pari.ellinit(pari.elltwist(E, -m))]) for m in fam))
        assert len(r) == 1 and set(r) <= {0, 2}
        out[q] = next(iter(r))
    two = [q for q, v in out.items() if v == 2]
    print(f"ranks, d = {d}: the 2-Selmer rank of the family is 2 at q = {two} and 0 at the other inert q < 60, "
          f"{[q for q, v in out.items() if v == 0]}", flush=True)
    assert all(q in two for a, q in PAIRS if a == d)


def rule(d, Q):
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    E = pari.ellinit(CURVES[d])
    e = pari.ellrankinit(E)
    PE = pari.ellrank(E)[3][0]
    tab, ctl = Counter(), 0
    for q in [int(q) for q in pari.primes([3, Q])]:
        if q == d or pari.kronecker(-d, q) != -1:
            continue
        Eq = pari.ellinit(E, q)
        two = pari.ellmul(Eq, PE, (q + 1) // 2) == [0]
        four = pari.ellmul(Eq, PE, (q + 1) // 4) == [0] if (q + 1) % 4 == 0 else False
        m = q if q % 4 == 3 else 4 * q
        r = pari.ellrank([e, pari.ellinit(pari.elltwist(E, -m))])
        sel = int(r[1]) + int(r[2])
        tab[(bool(two), sel)] += 1
        ctl += (sel == 2) != bool(four)
    n = sum(tab.values())
    print(f"rule, d = {d}: {n} inert q ≤ {Q}; (P_E in 2E(F_q), 2-Selmer rank at q*): {dict(sorted(tab.items()))}; "
          f"control, the rule with 4E(F_q) fails at {ctl}", flush=True)
    assert set(tab) <= {(True, 2), (False, 0)} and ctl > 0


def field(d, q):
    import cypari2
    pari = cypari2.Pari()
    P = pari(POLS[(d, q)])
    f = pari.elldivpol(pari.ellinit(CURVES[d]), 2)
    six = [g[0] for g in pari.nfsubfields(P, 6)]
    holds = [g for g in six if pari.nfisincl(f, g) != 0]
    print(f"field, d = {d}, q = {q}: P irreducible: {bool(pari.polisirreducible(P))}; {len(six)} sextic subfields, "
          f"{len(holds)} holding L: {[str(pari.polredabs(g)) for g in holds]}", flush=True)
    assert pari.polisirreducible(P) and holds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, default=2000000)
    ap.add_argument("--T", type=int, default=10000)
    ap.add_argument("--Q", type=int, default=1500)
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    for d in sorted({d for d, _ in PAIRS}):
        ranks(d)
        rule(d, a.Q)
    for d, q in PAIRS:
        field(d, q)
        run(d, q, a.X, a.T, a.workers)


if __name__ == "__main__":
    main()
