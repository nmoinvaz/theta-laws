"""Law 156: where the odd bound of (152) is reached, at d = 7.

Notation as in heegner50.py: in a run with Z_0 odd, (152) gives v₂(∇^ℓ Z_j) ≥ ℓ + 1 at odd ℓ. Then at every odd ℓ ≥ 3

    (156)  v₂(∇^ℓ Z_j) = ℓ + 1  ⟺  ∇²Z_0 ≡ 4 (mod 8) and j ≡ j*(ℓ mod 4) (mod 2),

with j*(3) = 0 where ∇³Z_0 ≡ 16 (mod 32) and 1 where 32 | ∇³Z_0, and j*(1) the same from ∇⁵Z_0 mod 128. So where
∇²Z_0 ≡ 4 (mod 8) the bound is reached at the j of one parity, which depends on ℓ mod 4 only, and where 8 | ∇²Z_0 at
no ℓ and j. With one prime the parity is the same at every ℓ.

The script reads the values of heegner49.py, computed or from its --dump, so --max, --max2, --maxhi, --top and
--load are as there. It counts the pairs (ℓ, j) with odd ℓ ≥ 3 where the two sides agree, and the runs by case.

Controls: the same rule one level up, v₂(∇^ℓ Z_j) = ℓ + 2 decided by ℓ = 3 at j mod 2 or j mod 4; the law on the
sequences without E_j and with u for u_j of heegner50.py.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/heegner53.py [--max 200] [--max2 600]
       [--maxhi 600] [--top J] [--jobs 4] [--load PREFIX]
"""

from collections import Counter

import heegner49
import twist
from heegner38 import ramified2
from heegner41 import v2
from heegner50 import diffs, runs

INF = 10 ** 6


def lev(Z, n, j):
    w = diffs(Z, n)[j]
    return v2(w) if w else INF


def law(Z):
    """the right side of (156) at every (ℓ, j) of the run, from ∇²Z_0, ∇³Z_0 and ∇⁵Z_0"""
    even = lev(Z, 2, 0) == 2
    js = {3: 0 if lev(Z, 3, 0) == 4 else 1, 1: 0 if len(Z) > 5 and lev(Z, 5, 0) == 6 else 1}
    return lambda n, j: even and j % 2 == js[n % 4]


def tally(R, c, name):
    for ps, Z in R:
        if len(Z) < 4:
            continue
        rule = law(Z)
        c[name, "runs"] += 1
        bad = 0
        for n in range(3, len(Z), 2):
            for j in range(len(Z) - n):
                c[name, "n"] += 1
                ok = (lev(Z, n, j) == n + 1) == rule(n, j)
                c[name] += ok
                bad += not ok
        c[name, "bad runs"] += bad > 0
        if name == "ok":
            c["case", lev(Z, 2, 0) == 2, lev(Z, 3, 0) == 4] += 1
            if lev(Z, 2, 0) == 2 and len(Z) > 5:
                c["flip", len(ps)] += (lev(Z, 3, 0) == 4) != (lev(Z, 5, 0) == 6)
                c["flip", len(ps), "n"] += 1
            for m in (2, 4):                                            # one level up, by ℓ = 3 at j mod m
                for n in range(3, len(Z), 2):
                    for j in range(len(Z) - n):
                        if j % m + 3 < len(Z):
                            c["up", m, "n"] += 1
                            c["up", m] += (lev(Z, n, j) == n + 2) == (lev(Z, 3, j % m) == 5)


def main():
    args = heegner49.options().parse_args()
    d = 7
    work, rows, errs = heegner49.values(d, args)
    print(f"# d = {d}: {len({r[:2] for r in rows})} 𝔫, {len(rows)} values of each weight; {errs}")
    P = {q: v for q, v in twist.Field(d).primes(max(args.max, args.max2 // 5, 3000) + 1).items() if q > 3}
    F = heegner49.F
    good = {u: [i for i, r in enumerate(ramified2(F, F.chars[F.unit_char(x, P)])) if r == 0]
            for u, x in heegner49.U.items()}
    c = Counter()
    tally(runs(rows, good, labeled=True)[0], c, "ok")
    tally(runs(rows, good, with_e=False, labeled=True)[0], c, "no E")
    tally(runs(rows, good, alt=False, labeled=True)[0], c, "no alt")
    print(f"(156) {c['ok']} of {c['ok', 'n']} pairs (ℓ, j), odd ℓ ≥ 3, in {c['ok', 'runs']} runs, failing in "
          f"{c['ok', 'bad runs']}")
    print(f"  runs: ∇²Z_0 ≡ 4 mod 8 with ∇³Z_0 ≡ 16 mod 32 (even j) {c['case', True, True]}, with 32 | ∇³Z_0 (odd j) "
          f"{c['case', True, False]}; 8 | ∇²Z_0 (no j) {c['case', False, True] + c['case', False, False]}")
    for k in (1, 2):
        if c["flip", k, "n"]:
            print(f"  where ∇²Z_0 ≡ 4 mod 8, with {k} prime{'s' if k > 1 else ''}: the parity at ℓ ≡ 1 mod 4 differs "
                  f"from ℓ ≡ 3 in {c['flip', k]} of {c['flip', k, 'n']} runs")
    for m in (2, 4):
        print(f"  control, one level up by ℓ = 3 at j mod {m}: {c['up', m]} of {c['up', m, 'n']}")
    for name, label in (("no E", "without E_j"), ("no alt", "with u for u_j")):
        print(f"  control, {label}: {c[name]} of {c[name, 'n']} pairs, failing in {c[name, 'bad runs']} of "
              f"{c[name, 'runs']} runs")


if __name__ == "__main__":
    main()
