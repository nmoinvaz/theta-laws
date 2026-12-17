"""Finite check for weights-2-adic.md: the per-run dichotomies of Theorem 2 on the (152) runs of heegner50.py.

Theorem 2 says that where Z_0 is odd, for every ℓ ≥ 2 and j, v₂(∇^ℓ Z_j) ≥ ℓ, and that in each run

- at even ℓ ≥ 2, v₂(∇^ℓ Z_j) = ℓ either at every (ℓ, j) or at none, the first exactly where v₂(∇² Z_0) = 2;
- at odd ℓ ≥ 3, v₂(∇^ℓ Z_j) = ℓ either at every (ℓ, j) or at none, the second exactly where ∇³ Z_0 ≡ 0 mod 16.

So (152) holds in a run exactly where it holds at ℓ = 3 and j = 0. The script counts the runs that follow each
dichotomy, and the same for the controls of heegner50.py: Z_j without E_j, and with u for u_j.

Section 7 shows that κ² and ρ depend only on the unit and the parity of k₃, so (152) holds at every 𝔫 of a class
where it holds at ℓ = 3 and j = 0 at one 𝔫 with Z_0 odd. The script lists, for each of the 32 classes, the runs with
Z_0 odd and those with ∇³ Z_0 ≡ 0 mod 16.

usage: uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/steps.py [--load PREFIX]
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


def vals(Z, n):
    return [v2(w) if w else INF for w in heegner50.diffs(Z, n)]


def check(R):
    """counts for the runs R: the floor ℓ, and the two dichotomies with their predictors"""
    c = Counter()
    for Z in R:
        J = len(Z)
        if J < 5:
            continue
        c["runs"] += 1
        floor, even, odd = True, set(), set()
        for n in range(2, J):
            vs = vals(Z, n)
            floor &= all(x >= n for x in vs)
            (even if n % 2 == 0 else odd).update(x == n for x in vs)
        c["floor"] += floor
        c["even one way"] += len(even) == 1
        c["odd one way"] += len(odd) == 1
        if len(even) == 1:
            c["even predicted"] += even == {vals(Z, 2)[0] == 2}
        if len(odd) == 1:
            c["odd predicted"] += odd == {vals(Z, 3)[0] == 3}
        c["odd above"] += odd == {False}
    return c


def run(ps, rs, k3, D, u, good):
    """Z_0, Z_1, ... of (152) at one 𝔫, parity and unit, as in heegner50.runs, stopping at the first even Z_j"""
    Z, k = [], len(ps)
    for j in range(len(D[u])):
        uj = neg(u) if j % 2 else u
        T, _, e = heegner49.FAMS[uj, k3]
        f = int(("√−7" in uj) + k3) % 2 == 0
        F = k + F_U[uj][k3] + len(good[uj]) if j == 0 else k + j + 1 + f
        x = int(D[uj][j]) * heegner50.euler(T, e, ps, rs, j, good[uj]) % 2 ** (heegner50.K + F + 8)
        if x == 0 or v2(x) != F:
            break
        z = (x >> F) % 2 ** heegner50.K
        Z.append(z if z % 4 == 1 else -z % 2 ** heegner50.K)
    return Z


def classes(rows, good):
    """by unit and parity: the runs with Z_0 odd and j ≤ 3 at least, and those with ∇³ Z_0 ≡ 0 mod 16"""
    by = defaultdict(dict)
    for ps, rs, u, k3, X in rows:
        by[ps, rs, k3][u] = X
    out = Counter()
    for (ps, rs, k3), D in by.items():
        for u in D:
            Z = run(ps, rs, k3, D, u, good)
            if len(Z) >= 4:
                out[u, k3, "runs"] += 1
                out[u, k3, "ok"] += heegner50.diffs(Z, 3)[0] % 16 == 0
    return out


def main():
    args = heegner49.options().parse_args()
    d = 7
    work, rows, errs = heegner49.values(d, args)
    print(f"# d = {d}: {len({r[:2] for r in rows})} 𝔫, {len(rows)} values of each weight; {errs}")
    P = {q: v for q, v in twist.Field(d).primes(max(args.max, args.max2 // 5, 3000) + 1).items() if q > 3}
    F = heegner49.F
    good = {u: [i for i, r in enumerate(ramified2(F, F.chars[F.unit_char(x, P)])) if r == 0]
            for u, x in heegner49.U.items()}
    for name, R in (("Z_j of (152)", heegner50.runs(rows, good)[0]),
                    ("control without E_j", heegner50.runs(rows, good, with_e=False)[0]),
                    ("control with u for u_j", heegner50.runs(rows, good, alt=False)[0])):
        c = check(R)
        print(f"{name}: {c['runs']} runs with j ≤ 4 at least; v₂(∇^ℓ Z_j) ≥ ℓ at every ℓ ≥ 2 in {c['floor']}; "
              f"even ℓ one way in {c['even one way']}, as v₂(∇² Z_0) predicts in {c['even predicted']}; "
              f"odd ℓ ≥ 3 one way in {c['odd one way']}, as ∇³ Z_0 mod 16 predicts in {c['odd predicted']}, "
              f"above ℓ in {c['odd above']}")
    c = classes(rows, good)
    for u in sorted(heegner49.U):
        print(f"u = {u}: runs with Z_0 odd, and with ∇³ Z_0 ≡ 0 mod 16, "
              + "; ".join(f"k₃ {'odd' if k3 else 'even'} {c[u, k3, 'runs']}, {c[u, k3, 'ok']}" for k3 in (False, True)))

if __name__ == "__main__":
    main()
