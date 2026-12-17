"""Finite check for weights-2-adic.md, Proposition S: the bound of (152) is reached at every ℓ.

In a run with Z_0 odd at 𝔫 of k primes, Lemma 2's inclusion–exclusion puts 2^c A and 2^c B of Theorem 2 in the
class InG 0 of ThetaLaws/Weights/Reach152.lean, with c = k + e + 1. So from ℓ = c + 2 on, min(v₂(∇^ℓ Z_0) − ℓ, 2)
has period P = 2^(c+1) in ℓ, and v₂(∇^ℓ Z_0) = ℓ + 1 at every odd ℓ ≥ 3 follows from the odd ℓ < c + 2 + P. At
even ℓ, Theorem 2 (b) gives v₂(∇^ℓ Z_j) = ℓ at every even ℓ and j from v₂(∇² Z_0) = 2.

The script reads the values of heegner49.py, computed or from its --dump, with the deep options of run.sh: one
prime below 150 and j ≤ 31. It prints the runs with Z_0 odd that witness each case, v₂(∇Z_0) = 2 for ℓ = 1,
v₂(∇² Z_0) = 2 for even ℓ, and v₂(∇^ℓ Z_0) = ℓ + 1 at every odd 3 ≤ ℓ < c + 2 + P for odd ℓ; the runs that witness
all three; and the residues Z_0, …, Z_11 mod 2^48 of the first with c = 2, which Reach152.lean reads. Then the
period itself, at every run and every ℓ ≥ c + 2 with ℓ + P in range, and whether in a run the odd bound is reached at
every odd ℓ or at none, which the period does not need.

Controls: the period on the sequence without E_j of heegner50.py, and the runs where the odd bound is not reached.
The sequence with u for u_j is a moment sequence of the same shape, and the period holds there too.

usage: uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/reach152.py \
       --fields 7 --top 31 --max 150 --max2 0 --maxhi 150 [--load PREFIX]
"""

import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
import heegner49  # noqa: E402
import heegner50  # noqa: E402
import twist  # noqa: E402
from heegner38 import ramified2  # noqa: E402
from heegner41 import F_U, neg, v2  # noqa: E402

INF = 10 ** 6
LEAN = 12                                             # Z_0, …, Z_11 for the c = 2 witness


def run(ps, rs, k3, D, u, good, alt=True, with_e=True):
    """Z_0, Z_1, … of (152) mod 2^K at one 𝔫, parity and unit, as in heegner50.runs, to the first even Z_j"""
    Z, k = [], len(ps)
    for j in range(len(D[u])):
        uj = neg(u) if j % 2 and alt else u
        T, _, e = heegner49.FAMS[uj, k3]
        f = int(("√−7" in uj) + k3) % 2 == 0
        F = k + F_U[uj][k3] + len(good[uj]) if j == 0 else k + j + 1 + f
        x = int(D[uj][j]) * (heegner50.euler(T, e, ps, rs, j, good[uj]) if with_e else 1) % 2 ** (heegner50.K + F + 8)
        if x == 0 or v2(x) != F:
            break
        z = (x >> F) % 2 ** heegner50.K
        Z.append(z if z % 4 == 1 else -z % 2 ** heegner50.K)
    return Z


def level(Z, n):
    """v₂(∇ⁿ Z_0), INF where it is 0 mod 2^K"""
    w = heegner50.diffs(Z, n)[0]
    return v2(w) if w else INF


def clip(Z, n):
    """min(v₂(∇ⁿ Z_0) − n, 2), the part of the level that Proposition S carries"""
    return min(level(Z, n) - n, 2)


def period(Z, c):
    """the ℓ ≥ c + 2 with ℓ + 2^(c+1) in range, and those where clip at ℓ and ℓ + 2^(c+1) disagree"""
    P = 2 ** (c + 1)
    ls = [n for n in range(c + 2, len(Z)) if n + P < len(Z)]
    return len(ls), sum(clip(Z, n) != clip(Z, n + P) for n in ls)


def main():
    args = heegner49.options().parse_args()
    d = 7
    work, rows, errs = heegner49.values(d, args)
    print(f"# d = {d}: {len({r[:2] for r in rows})} 𝔫, {len(rows)} values of each weight; {errs}")
    P_ = {q: v for q, v in twist.Field(d).primes(max(args.max, args.max2 // 5, 3000) + 1).items() if q > 3}
    F = heegner49.F
    good = {u: [i for i, r in enumerate(ramified2(F, F.chars[F.unit_char(x, P_)])) if r == 0]
            for u, x in heegner49.U.items()}
    by = defaultdict(dict)
    for ps, rs, u, k3, X in rows:
        by[ps, rs, k3][u] = X
    cnt = Counter()
    wit = defaultdict(list)
    lean = None
    for (ps, rs, k3), D in sorted(by.items()):
        for u in sorted(D):
            e = int(int(("√−7" in u) + k3) % 2 == 0)
            c = len(ps) + e + 1
            L = c + 2 + 2 ** (c + 1)
            name = f"p = {ps[0] if len(ps) == 1 else ps}, u = {u}, k₃ {'odd' if k3 else 'even'}"
            for kind, kw in (("Z", {}), ("no E", {"with_e": False}), ("u for u_j", {"alt": False})):
                Z = run(ps, rs, k3, D, u, good, **kw)
                n, bad = period(Z, c)
                cnt[kind, "runs"] += n > 0
                cnt[kind, "pairs"] += n
                cnt[kind, "bad"] += bad
                cnt[kind, "bad runs"] += bad > 0
                if kind != "Z" or not Z:
                    continue
                cnt["odd ℓ", "long", c] += len(Z) >= L
                one = len(Z) >= 2 and level(Z, 1) == 2
                even = len(Z) >= 3 and level(Z, 2) == 2
                odd = len(Z) >= L and all(level(Z, n) == n + 1 for n in range(3, L, 2))
                cnt["odd ℓ", "not reached", c] += len(Z) >= L and not odd
                at = {level(Z, n) == n + 1 for n in range(3, len(Z), 2)}
                cnt["odd ℓ", "runs"] += bool(at)
                cnt["odd ℓ", "one way"] += len(at) == 1
                cases = (("ℓ = 1", one), ("even ℓ", even), (("odd ℓ", c), odd), (("all", c), one and even and odd))
                for key, ok in cases:
                    if ok:
                        wit[key].append(name)
                if c == 2 and one and even and odd and lean is None:
                    lean = (name, Z[:LEAN])
    print(f"runs with Z_0 odd: {cnt['Z', 'runs']}")
    print(f"ℓ = 1, v₂(∇Z_0) = 2: {len(wit['ℓ = 1'])} runs")
    print(f"even ℓ, v₂(∇² Z_0) = 2: {len(wit['even ℓ'])} runs")
    for c in (2, 3):
        L = c + 2 + 2 ** (c + 1)
        print(f"odd ℓ, c = {c}: v₂(∇^ℓ Z_0) = ℓ + 1 at every odd 3 ≤ ℓ < {L} in {len(wit['odd ℓ', c])} of "
              f"{cnt['odd ℓ', 'long', c]} runs; all three in {len(wit['all', c])}: " + "; ".join(wit["all", c]))
    name, Z = lean
    print(f"Reach152.lean witness: {name}, c = 2, Z_0 … Z_{LEAN - 1} mod 2^{heegner50.K}:")
    print("  " + ", ".join(map(str, Z)))
    print("  v₂(∇^ℓ Z_0), ℓ = 1 … 11: " + " ".join(str(level(Z, n)) for n in range(1, LEAN)))
    print(f"the period 2^(c+1) from ℓ = c + 2, min(v₂(∇^ℓ Z_0) − ℓ, 2): {cnt['Z', 'pairs'] - cnt['Z', 'bad']} of "
          f"{cnt['Z', 'pairs']} pairs agree, in {cnt['Z', 'runs'] - cnt['Z', 'bad runs']} of {cnt['Z', 'runs']} runs")
    labels = (("no E", "control, without E_j"), ("u for u_j", "with u for u_j, also of the shape of Lemma 2"))
    for kind, label in labels:
        print(f"{label}: {cnt[kind, 'pairs'] - cnt[kind, 'bad']} of {cnt[kind, 'pairs']} pairs agree, "
              f"fails in {cnt[kind, 'bad runs']} of {cnt[kind, 'runs']} runs")
    print(f"odd ℓ ≥ 3: v₂(∇^ℓ Z_0) = ℓ + 1 at every odd ℓ of a run or at none, in {cnt['odd ℓ', 'one way']} of "
          f"{cnt['odd ℓ', 'runs']} runs")
    print("control, runs where the odd bound is not reached: "
          + ", ".join(f"c = {c} {cnt['odd ℓ', 'not reached', c]} of {cnt['odd ℓ', 'long', c]}" for c in (2, 3)))


if __name__ == "__main__":
    main()
