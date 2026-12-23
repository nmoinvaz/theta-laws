"""The κ theorem of (256): κ_c(α) is affine in the class, and three base cases fix it, at the 48 pairs (d, q).

Notation of inert-256.md. A class of the family is c = (n mod 8, (n/q)), with the coordinates

  x₁ = [n ≡ 3 mod 4],  x₂ = [n ≡ ±3 mod 8],  x₃ = [(n/q) = −1],  the characters (−1/·), (2/·), (q*/·) of n,

q* = ±q ≡ 1 mod 4. For an admissible α (Step 6 of the page) let κ_c(α) = [s = 2] + #{p | n : α is a nonsquare mod 𝔓_p}
at the least n of the class c, with s of ellrank. The theorem proved on the page from the Cassels–Tate pairing, the CM
isogeny of degree d and the valuation of α at q: for every admissible α,

  κ_c(α) = A + b₁x₁ + b₂x₂ + b₃x₃,   b₃ = [v_𝔔(α) odd] for a prime 𝔔 of F of degree 1 over q,   A = [s = 2] at n = 1.

The steps, at every pair, each with a changed input that fails it:

  hyp      the hypotheses H1 to H4 of the proof: the cubic has no root in Q₂ and L has one real place, d ≡ 3 mod 8,
           q is inert in K, and n ↦ −dn adds (0, 1, 1) to x. Mutants: a cubic with a root in Q₂, three real roots,
           d = 7, q split in K, n ↦ dn.
  sum      for each of the 64 solutions α of the norm condition, κ(c₂, c_q) = f(c₂) + g(c_q) (claim 1, the cross-class
           identity). Mutant: one κ_c flipped.
  affine   f is affine in (x₁, x₂) (claim 2, the isogeny): κ(c₂, c_q) + κ(5c₂, c_q) does not depend on c. Mutant:
           f(1) flipped, which stays a sum.
  valuation b₃ is the parity of the valuation of α at the primes of degree 1 over q (Proposition 1). Mutant: the parity
           at the primes of degree 2.
  local    where ξ_E is trivial in L_w at the prime over 2, b₂ = [(−d, α)_𝔓 = −1], the Hilbert symbol in F_𝔓 = L_w at a
           prime of F over 2, from the local cochains at 2 (Proposition 3). Mutant: (−1, α)_𝔓.
  three    s of ellrank at the least m of the classes x = 0, e₁, e₂, that is (n mod 8, (n/q)) = (1, +), (7, +),
           (5, +), give A, b₁, b₂; with b₃ from the valuation, the κ_c at the other five classes are predicted for
           all 64 α and equal ellrank's. Mutant: one base case changed.
  law      α* = α u* with u* = (−1)^{b₁} 2^{b₂} q*^{b₃} has κ_c = A at all eight classes, and [s = 2] ≡ A + #{p | n :
           α* nonsquare mod 𝔓_p} at every twist of the family with m ≤ X. Mutants: A + 1; α* q.

ellrank is called with ellrankinit(E) and, where PARI 2.19.1 raises "bug in ellrank", directly on the twist; the number
of such twists is printed and none is skipped.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_kappa.py [--X 500000] [--qmax 200]
       [--d 11 ...] [--workers 4]
"""

import argparse
import itertools
import time
from collections import Counter

import cypari2

import inert_256_q as Q
from inert_255_proof import loc_sq
from inert_256_fit import eight_classes, family
from inert_257 import inert_primes

ZERO = (0, 0, 0)
E1, E2, E3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
THREE = (ZERO, E1, E2)
OTHERS = [x for x in itertools.product((0, 1), repeat=3) if x not in THREE]


def coords(pari, n, q):
    return (int(n % 4 == 3), int(n % 8 in (3, 5)), int(int(pari.kronecker(n, q)) == -1))


def classes_by_coords(pari, q, reps, fam):
    out = {coords(pari, fam[m], q): m for m in reps.values()}
    assert len(out) == 8
    return out


def kappa_vector(pari, D, alpha, base, res, fam):
    """κ_c(α) at the eight base cases, by coordinates"""
    return {x: (int(res[m][2] == 2) + Q.count_s(pari, D, alpha, fam[m], {})) % 2 for x, m in base.items()}


def evaluate(form, x):
    A, b = form
    return (A + sum(bi * xi for bi, xi in zip(b, x))) % 2


def is_sum(kv):
    """κ(c₂, c_q) = f(c₂) + g(c_q): κ(u, 0) + κ(u, 1) is the same for the four u"""
    return len({kv[(a, b, 0)] ^ kv[(a, b, 1)] for a in (0, 1) for b in (0, 1)}) == 1


def is_affine(kv):
    return all(evaluate((kv[ZERO], tuple(kv[e] ^ kv[ZERO] for e in (E1, E2, E3))), x) == k for x, k in kv.items())


def from_three(kv, b3):
    """(A, b) from the classes 0, e₁, e₂ and the given b₃"""
    return kv[ZERO], (kv[E1] ^ kv[ZERO], kv[E2] ^ kv[ZERO], b3)


def affine_solutions(kv, b3):
    """the number of affine functions A + b·x with b₃ as given that agree with kv at the three classes"""
    return sum(all(evaluate((A, (b1, b2, b3)), x) == kv[x] for x in THREE)
               for A in (0, 1) for b1 in (0, 1) for b2 in (0, 1))


def parity_at_degree(pari, D, alpha, prs, deg):
    """the parities of the valuation of α at the primes of degree deg of F over q"""
    return {int(pari.nfeltval(D["F"], alpha, pr)) % 2 for pr in prs if int(pr[3]) == deg}


def class_shift(pari, d, q, sign=-1):
    """the coordinates of n and of sign·d·n differ by this vector, for the odd n < 400 prime to d q"""
    out = set()
    for n in range(1, 400, 2):
        if n % d and n % q:
            out.add(tuple(a ^ b for a, b in zip(coords(pari, n, q), coords(pari, sign * d * n, q))))
    return out


def hypotheses(pari, d, q, Lpol, mutant=None):
    """the failed hypotheses; mutant names one changed input"""
    pol = pari("t^3 + t") if mutant == "a cubic with a root in Q_2" else Lpol
    pol_real = pari("t^3 - 3*t + 1") if mutant == "a cubic with three real roots" else Lpol
    dd = 7 if mutant == "d = 7" else d
    qq = next(p for p in range(3, 400) if pari.isprime(p) and int(pari.kronecker(-d, p)) == 1) \
        if mutant == "q split in K" else q
    sign = 1 if mutant == "n -> d n" else -1
    bad = []
    if len(pari.factorpadic(pol, 2, 40)[0]) != 1:
        bad.append("H1: root in Q_2")
    if int(pari.poldisc(pol_real)) >= 0:
        bad.append("H1: three real roots")
    if dd % 8 != 3:
        bad.append("H2: d mod 8")
    if int(pari.kronecker(-d, qq)) != -1:
        bad.append("H3: q split")
    if class_shift(pari, d, q, sign) != {(0, 1, 1)}:
        bad.append("H4: class shift")
    return bad


MUTANT_HYP = ("a cubic with a root in Q_2", "a cubic with three real roots", "d = 7", "q split in K", "n -> d n")


def local_two(pari, D, Lq, d, alphas, bs):
    """where ξ_E is a square at the prime of L over 2: the number of α with b₂ = [(−d, α)_𝔓 = −1] at the primes 𝔓 of
    F over 2, and the number with the mutant (−1, α)_𝔓; None where ξ_E is not trivial at 2"""
    F = D["F"]
    if not loc_sq(pari, Lq, D["xi"], 2):
        return None
    prs = [pr for pr in pari.idealprimedec(F, 2) if int(pr[2]) == 3 and int(pr[3]) == 1]
    assert len(prs) == 2

    def hit(u):
        return sum({int(pari.nfhilbert(F, u, al, pr) == -1) for pr in prs} == {b[1]} for al, b in zip(alphas, bs))

    return hit(-d), hit(-1)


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
    kvs = [kappa_vector(pari, D, al, base, res, fam) for al in sols]
    R = Counter()
    bs = []
    for al, kv in zip(sols, kvs):
        b3 = parity_at_degree(pari, D, al, prs, 1)
        assert len(b3) == 1
        b3 = b3.pop()
        A, b = from_three(kv, b3)
        bs.append(b)
        R["sum"] += is_sum(kv)
        R["affine"] += is_affine(kv)
        R["valuation"] += (kv[E3] ^ kv[ZERO]) == b3
        R["valuation mutant"] += parity_at_degree(pari, D, al, prs, 2) != {b3}
        R["five"] += all(evaluate((A, b), x) == kv[x] for x in OTHERS)
        R["unique"] += affine_solutions(kv, b3) == 1
        k_alt = dict(kv)
        k_alt[E3] ^= 1
        R["sum mutant"] += not is_sum(k_alt)
        k_f1 = {x: v ^ int(x[:2] == (0, 0)) for x, v in kv.items()}
        R["affine mutant"] += is_sum(k_f1) and not is_affine(k_f1)
        k_b = dict(kv)
        k_b[E1] ^= 1
        A2, b2 = from_three(k_b, b3)
        R["three mutant"] += not all(evaluate((A2, b2), x) == kv[x] for x in OTHERS)
    assert len(set(map(tuple, bs))) == 8 and all(c == 8 for c in Counter(bs).values())
    loc = local_two(pari, D, Lq, d, sols, bs)
    al0, kv0 = sols[0], kvs[0]
    A0, b0 = from_three(kv0, parity_at_degree(pari, D, al0, prs, 1).pop())
    ustar = (-1) ** b0[0] * 2 ** b0[1] * (q if q % 4 == 1 else -q) ** b0[2]
    alstar = pari.lift(pari.Mod(al0 * ustar, D["F"].nf_get_pol()))
    kstar = kappa_vector(pari, D, alstar, base, res, fam)
    n1 = q if q % 4 == 3 else 4 * q
    assert A0 == int(res[n1][2] == 2) and set(kstar.values()) == {A0}
    return dict(R=R, loc=loc, A=A0, b=b0, ustar=ustar, alstar=alstar, base=base)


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
    npairs = ntw = nbad = nloc = 0
    tot = Counter()
    for d in a.d:
        D = Q.fixed_field(pari, d)
        qs = [q for q in inert_primes(pari, d, a.qmax) if Q.rank2(pari, D, d, q)]
        fams = {q: family(pari, D["E"], d, q, a.X)[0] for q in qs}
        res = Q.ranks(d, sorted({m for f in fams.values() for m in f}), a.workers)
        print(f"d = {d}: rank-2 inert q ≤ {a.qmax}: {qs}; {sum(len(f) for f in fams.values())} twists with m ≤ "
              f"{a.X}, ellrank direct at {Q.FALLBACK[d]}, {time.time() - t0:.0f} s", flush=True)
        for q in qs:
            fam = fams[q]
            hyp = hypotheses(pari, d, q, D["Lpol"])
            hyp_mut = {m: hypotheses(pari, d, q, D["Lpol"], m) for m in MUTANT_HYP}
            P = pair_step(pari, d, q, D, fam, res)
            R, A = P["R"], P["A"]
            print(f"hyp, d = {d}, q = {q:3d}: failed {hyp}; each mutant fails: {all(hyp_mut.values())}", flush=True)
            print(f"kappa, d = {d}, q = {q:3d}: of 64 solutions, sum {R['sum']}, affine {R['affine']}, b₃ = parity at "
                  f"the degree-1 primes {R['valuation']}, the other five classes predicted from three {R['five']} "
                  f"(one affine function fits the three and b₃: {R['unique']}); mutants fail at {R['sum mutant']}, "
                  f"{R['affine mutant']}, {R['valuation mutant']} (degree-2 parity), {R['three mutant']} (base case "
                  f"changed)", flush=True)
            assert not hyp and all(hyp_mut.values())
            assert all(R[k] == 64 for k in ("sum", "affine", "valuation", "five", "unique"))
            assert all(R[k] > 0 for k in ("sum mutant", "affine mutant", "valuation mutant", "three mutant"))
            if P["loc"] is not None:
                good, mut = P["loc"]
                print(f"local, d = {d}, q = {q:3d}: ξ_E is trivial at 2; b₂ = [(−d, α)_𝔓 = −1] for {good} of 64; "
                      f"mutant (−1, α)_𝔓: {mut} of 64", flush=True)
                assert good == 64 and mut < 64
                nloc += 1
                tot["local mutant"] += 1
            cache = {}
            bad = sum((res[m][2] == 2) != ((A + Q.count_s(pari, D, P["alstar"], n, cache)) % 2 == 1)
                      for m, n in fam.items())
            alq = pari.lift(pari.Mod(P["alstar"] * q, D["F"].nf_get_pol()))
            mq = Q.law_failures(pari, D, fam, res, A, alq)
            m1 = Q.law_failures(pari, D, fam, res, A + 1, P["alstar"]) == len(fam)
            print(f"law, d = {d}, q = {q:3d}: A = {A}, b = {P['b']}, u* = {P['ustar']}; {len(fam)} twists with m ≤ "
                  f"{a.X}, failures {bad}; α* q fails at {mq}; A + 1 fails at all: {m1}", flush=True)
            assert bad == 0 and mq > 0 and m1
            npairs += 1
            ntw += len(fam)
            nbad += bad
            for k in ("sum mutant", "affine mutant", "valuation mutant", "three mutant"):
                tot[k] += R[k] > 0
            tot["hyp mutants"] += all(hyp_mut.values())
            tot["α* q"] += mq > 0
            tot["A + 1"] += m1
    print(f"total: {npairs} pairs, {ntw} twists, failures {nbad}; ξ_E trivial at 2 at {nloc} pairs, where b₂ is the "
          f"Hilbert symbol for all 64 α; ellrank called directly at {sum(Q.FALLBACK.values())} twists (none "
          f"skipped); mutants failing at {dict(tot)}; {time.time() - t0:.0f} s")
    assert nbad == 0
    assert all(v == npairs for k, v in tot.items() if k != "local mutant") and tot["local mutant"] == nloc


if __name__ == "__main__":
    main()
