"""Why the eight base cases of (256) give one κ: the finite steps, at the 48 pairs (d, q) of inert_256_q.py.

Notation of inert-256.md. A class of the family is c = (n mod 8, (n/q)), with the coordinates

  x₁ = [n ≡ 3 mod 4],  x₂ = [n ≡ ±3 mod 8],  x₃ = [(n/q) = −1],  that is, the characters (−1/·), (2/·), (q*/·) of n,

q* = ±q ≡ 1 mod 4. For α ∈ F(S, 2) with N_{F/L}(α) ≡ ξ₂ let κ_c(α) = t + #{p | n : α is a nonsquare mod 𝔓_p} at the
least n of the class c, t = [s = 2]. The claim, derived in the draft work/kappa_256.md from the Cassels–Tate pairing
and the CM isogeny of degree d, and checked here: κ_c(α) is an affine function A + b·x of the class, for every α,
with

  κ(c_2, c_q) + κ(5 c_2, c_q) = a  and  κ(c_2, c_q) + κ(c_2, −c_q) = y  independent of c,

and A = κ(1) = [s = 2] at n = 1, the κ of (256). Since α ↦ α u with u in ⟨−1, 2, q*⟩ adds the character of u to
b, there is one α* = α u* with κ_c(α*) = A in all eight classes, and u* is read off from four base cases. The steps:

  solutions  at each pair, the 64 solutions α of the norm condition (no condition on the valuation at q): κ_c(α) is
             affine in c for every one of them; the eight vectors b occur eight times each; b₃ is the parity of the
             valuation of α at the two primes of degree 1 over q.
  four       s of ellrank at the four classes (1, +), (7, +), (5, +) and (1, −) of (n mod 8, (n/q)) gives A and b;
             u* = (−1)^{b₁} 2^{b₂} q*^{b₃}, and α* = α u* has κ_c(α*) = A at the other four classes, which are
             predicted, and checked against ellrank.
  law        α* gives [s = 2] ≡ A + #{p | n : α* a nonsquare mod 𝔓_p} at every twist of the family with m ≤ X.
controls: one predicted base case changed; α* q; A + 1; b₃ against the parity at the primes of degree 2 over q.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_kappa.py [--X 500000] [--qmax 200]
       [--d 11 ...]
"""

import argparse
import itertools
import time
from collections import Counter

import cypari2

import inert_256_q as Q
from inert_256_fit import eight_classes, family
from inert_257 import inert_primes

BASIS = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))


def coords(pari, n, q):
    return (int(n % 4 == 3), int(n % 8 in (3, 5)), int(int(pari.kronecker(n, q)) == -1))


def classes_by_coords(pari, q, reps, fam):
    out = {coords(pari, fam[m], q): m for m in reps.values()}
    assert len(out) == 8
    return out


def kappa_vector(pari, D, alpha, base, res, fam):
    """κ_c(α) at the eight base cases, by coordinates"""
    return {x: (int(res[m][2] == 2) + Q.count_s(pari, D, alpha, fam[m], {})) % 2 for x, m in base.items()}


def affine_fit(kv):
    """(A, b) read off the four classes of BASIS, and whether all eight agree with A + b·x"""
    A = kv[BASIS[0]]
    b = tuple((kv[e] + A) % 2 for e in BASIS[1:])
    ok = all((A + sum(bi * xi for bi, xi in zip(b, x))) % 2 == k for x, k in kv.items())
    return A, b, ok


def affine_solutions(kv):
    """the number of affine functions A + b·x that agree with kv at the three classes BASIS[:3]"""
    return sum(all((A + sum(bi * xi for bi, xi in zip(b, x))) % 2 == kv[x] for x in BASIS[:3])
               for A in (0, 1) for b in itertools.product((0, 1), repeat=3))


def parity_at_degree(pari, D, alpha, prs, deg):
    """the parities of the valuation of α at the primes of degree deg of F over q"""
    return {int(pari.nfeltval(D["F"], alpha, pr)) % 2 for pr in prs if int(pr[3]) == deg}


def pair_step(pari, d, q, D, fam, res):
    reps = eight_classes(pari, d, q, fam)
    assert len(reps) == 8
    base = classes_by_coords(pari, q, reps, fam)
    pari.setrand(1)
    Lq, sel, G, W, f = Q.selmer_step(pari, d, q, D, reps)
    D["L"] = Lq
    assert f["size"] == 3 and len(f["xe"]) == 1 and f["same"] and f["full"] and not f["triv"] and not f["split"]
    i2 = [i for i in G if i not in f["xe"]][0]
    sols, kernel, prs = Q.norm_solutions(pari, D, d, q, sel[i2], even=False)
    assert len(sols) == 64
    tally, par_ok, par_mut = Counter(), True, True
    for al in sols:
        A, b, ok = affine_fit(kappa_vector(pari, D, al, base, res, fam))
        assert ok
        par_ok &= parity_at_degree(pari, D, al, prs, 1) == {b[2]}
        par_mut &= parity_at_degree(pari, D, al, prs, 2) == {b[2]}
        tally[(A, b)] += 1
    al0 = sols[0]
    kv0 = kappa_vector(pari, D, al0, base, res, fam)
    A0, b0, _ = affine_fit(kv0)
    ustar = (-1) ** b0[0] * 2 ** b0[1] * (q if q % 4 == 1 else -q) ** b0[2]
    alstar = pari.lift(pari.Mod(al0 * ustar, D["F"].nf_get_pol()))
    kvs = kappa_vector(pari, D, alstar, base, res, fam)
    others = [x for x in base if x not in BASIS]
    k_alt = dict(kv0)
    k_alt[others[0]] ^= 1
    return dict(tally=tally, par_ok=par_ok, par_mut=not par_mut, A=A0, b=b0, ustar=ustar, alstar=alstar, base=base,
                const=set(kvs.values()), others_ok=all(kv0[x] == (A0 + sum(bi * xi for bi, xi in zip(b0, x))) % 2
                                                       for x in others),
                nthree=affine_solutions(kv0), mut_fit=not affine_fit(k_alt)[2])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, default=500000)
    ap.add_argument("--qmax", type=int, default=200)
    ap.add_argument("--d", type=int, nargs="*", default=list(Q.DS))
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    t0 = time.time()
    npairs = ntw = nbad = 0
    mutfail = Counter()
    for d in a.d:
        D = Q.fixed_field(pari, d)
        qs = [q for q in inert_primes(pari, d, a.qmax) if Q.rank2(pari, D, d, q)]
        fams = {q: family(pari, D["E"], d, q, a.X)[0] for q in qs}
        res = Q.ranks(d, sorted({m for f in fams.values() for m in f}), a.workers)
        print(f"d = {d}: rank-2 inert q ≤ {a.qmax}: {qs}; {sum(len(f) for f in fams.values())} twists with m ≤ "
              f"{a.X}, ellrank direct at {Q.FALLBACK[d]}, {time.time() - t0:.0f} s", flush=True)
        for q in qs:
            fam = fams[q]
            R = pair_step(pari, d, q, D, fam, res)
            bs = sorted(b for (A, b) in R["tally"])
            print(f"kappa, d = {d}, q = {q:3d}: 64 solutions, κ_c(α) affine in c for all 64; the {len(bs)} vectors b "
                  f"occur {sorted(set(R['tally'].values()))} times each, with A = {R['A']} at all; b₃ is the parity "
                  f"of the valuation at the degree-1 primes over q: {R['par_ok']}", flush=True)
            kv = kappa_vector(pari, D, R["alstar"], R["base"], res, fam)
            print(f"four, d = {d}, q = {q:3d}: from the four base cases b = {R['b']}, u* = {R['ustar']}; α* = α u* has "
                  f"κ_c = {sorted(set(kv.values()))} at all eight classes; the other four base cases are those "
                  f"predicted: {R['others_ok']}; three base cases leave {R['nthree']} affine functions", flush=True)
            assert R["par_ok"] and R["others_ok"] and set(kv.values()) == {R["A"]}
            assert set(R["tally"].values()) == {8} and len(bs) == 8
            cache = {}
            bad = 0
            for m, n in fam.items():
                bad += (res[m][2] == 2) != ((R["A"] + Q.count_s(pari, D, R["alstar"], n, cache)) % 2 == 1)
            tw = len(fam)
            n1 = q if q % 4 == 3 else 4 * q
            assert R["A"] == int(res[n1][2] == 2)
            alq = pari.lift(pari.Mod(R["alstar"] * q, D["F"].nf_get_pol()))
            mq = Q.law_failures(pari, D, fam, res, R["A"], alq)
            m1 = Q.law_failures(pari, D, fam, res, R["A"] + 1, R["alstar"]) == tw
            print(f"law, d = {d}, q = {q:3d}: {tw} twists with m ≤ {a.X}, failures {bad}; controls: a predicted base "
                  f"case changed breaks the fit: {R['mut_fit']}; α* q fails at {mq} twists; A + 1 fails at all: {m1}",
                  flush=True)
            assert bad == 0 and R["mut_fit"] and mq > 0 and m1 and R["par_mut"]
            npairs += 1
            ntw += tw
            nbad += bad
            mutfail["changed base case"] += R["mut_fit"]
            mutfail["α* q"] += mq > 0
            mutfail["A + 1"] += m1
            mutfail["b₃ against the degree-2 primes"] += R["par_mut"]
    print(f"total: {npairs} pairs, {ntw} twists, failures {nbad}; ellrank called directly at "
          f"{sum(Q.FALLBACK.values())} twists (none skipped); controls failing at {dict(mutfail)}; "
          f"{time.time() - t0:.0f} s")
    assert nbad == 0 and set(mutfail.values()) == {npairs}


if __name__ == "__main__":
    main()
