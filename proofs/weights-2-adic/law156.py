"""Finite check for weights-2-adic.md, Theorem 4: where the odd bound of (152) is reached, law (156).

In a run with Z_0 odd, at 𝔫 of k primes with |S| = k + e, Theorem 4 says:

    (a) at odd ℓ ≥ 3, v₂(∇^ℓ Z_j) = ℓ + 1 alternates in j where ∇²Z_0 ≡ 4 mod 8, and is constant in j where 8 | ∇²Z_0;
    (b) where ∇²Z_0 ≡ 4 mod 8 and |S| ≤ 2, ∇^(ℓ+4) Z_j ≡ 16 ∇^ℓ Z_j mod 2^(ℓ+6) at every ℓ ≥ 2 and j;
    (c) where 8 | ∇²Z_0, ∇^(ℓ+2) Z_j ≡ 4 ∇^ℓ Z_j mod 2^(ℓ+4) at every ℓ ≥ |S| + 2 and j, and at odd such ℓ
        ∇^ℓ Z_0 / 2^ℓ C₀ ≡ (ρ − κ²)/4 mod 4, which depends only on the class of u and k₃ mod 2 by Lemma 6.

The script checks (a), (b) and the period in (c) at every run. For each of the 32 classes it looks for a run with
8 | ∇²Z_0, where the odd bound not reached at one odd ℓ ≥ |S| + 2 gives ρ ≡ κ² mod 16 for the class, so that the bound
is reached at no odd ℓ ≥ |S| + 2 at any 𝔫 of the class with 8 | ∇²Z_0.

Controls: (b) with period 2 in place of 4, (b) where |S| = 3, (c) at ℓ < |S| + 2, and (b) and (c) on the
sequences without E_j and with u for u_j of heegner50.py.

Witnesses come from runs of any length that reach ℓ = |S| + 2 or |S| + 3. At the primes below 150, the runs with
Z_0 odd in six classes all have ∇²Z_0 ≡ 4 mod 8, and products of two primes supply witnesses there.

usage: uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/law156.py
       [options of heegner49.py] [--load PREFIX]
"""

import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import heegner49  # noqa: E402
import heegner50  # noqa: E402
import twist  # noqa: E402
from heegner38 import ramified2  # noqa: E402
from reach152 import run  # noqa: E402

M = 2 ** heegner50.K


def nab(Z, n, j):
    return heegner50.diffs(Z, n)[j] % M


def dv(x, m):
    return x % M % 2 ** m == 0


def checks(Z, s, c, name):
    """count (a)–(c) at one run with |S| = s"""
    L = len(Z)
    if L < 4:
        return
    odd2 = not dv(nab(Z, 2, 0), 3)
    for n in range(3, L - 1, 2):
        for j in range(L - n - 1):
            at, nxt = dv(nab(Z, n, j), n + 2), dv(nab(Z, n, j + 1), n + 2)
            c[name, "a", "n"] += 1
            c[name, "a"] += (nxt != at) if odd2 else (nxt == at)
    for n in range(2, L):
        for j in range(L - n):
            if odd2 and n + 4 < L - j:
                key = "b" if s <= 2 else "b, |S| = 3+"
                c[name, key, "n"] += 1
                c[name, key] += dv(nab(Z, n + 4, j) - 16 * nab(Z, n, j), n + 6)
                c[name, "b2", "n"] += 1
                c[name, "b2"] += dv(nab(Z, n + 2, j) - 4 * nab(Z, n, j), n + 4)
            if not odd2 and n + 2 < L - j:
                key = "c" if n >= s + 2 else "c, ℓ < |S| + 2"
                c[name, key, "n"] += 1
                c[name, key] += dv(nab(Z, n + 2, j) - 4 * nab(Z, n, j), n + 4)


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
    c = Counter()
    wit = {}
    classes = set()
    for (ps, rs, k3), D in sorted(by.items()):
        for u in sorted(D):
            Z = run(ps, rs, k3, D, u, good)
            e = int(int(("√−7" in u) + k3) % 2 == 0)
            s = len(ps) + e
            cls = (u, k3 % 2)
            n = s + 2 + (s + 3) % 2                                         # the least odd ℓ ≥ |S| + 2
            if n < len(Z) and dv(nab(Z, 2, 0), 3) and cls not in wit:
                wit[cls] = (ps, u, k3, n, dv(nab(Z, n, 0), n + 2))
            if len(Z) < 8:
                continue
            classes.add(cls)
            c["runs"] += 1
            checks(Z, s, c, "ok")
            checks(run(ps, rs, k3, D, u, good, with_e=False), s, c, "no E")
            checks(run(ps, rs, k3, D, u, good, alt=False), s, c, "no alt")
    print(f"# {c['runs']} runs with Z_0 odd and j ≤ 7 at least, {len(classes)} classes")
    for key, label in (("a", "(a) at odd ℓ ≥ 3, alternation or constancy in j"),
                       ("b", "(b) period 4 where ∇²Z_0 ≡ 4 mod 8, |S| ≤ 2"),
                       ("c", "(c) period 2 where 8 | ∇²Z_0, ℓ ≥ |S| + 2")):
        print(f"{label}: {c['ok', key]} of {c['ok', key, 'n']}")
    print("controls:")
    for key, label in (("b2", "(b) with period 2"), ("b, |S| = 3+", "(b) where |S| = 3"),
                       ("c, ℓ < |S| + 2", "(c) at ℓ < |S| + 2")):
        print(f"  {label}: {c['ok', key]} of {c['ok', key, 'n']}")
    for name, label in (("no E", "without E_j"), ("no alt", "with u for u_j")):
        print(f"  {label}: (a) {c[name, 'a']} of {c[name, 'a', 'n']}, (b) {c[name, 'b']} of {c[name, 'b', 'n']}, "
              f"(c) {c[name, 'c']} of {c[name, 'c', 'n']}")
    print(f"classes with a run where 8 | ∇²Z_0: {len(wit)} of 32; bound not reached at the least odd ℓ ≥ |S| + 2, so "
          f"ρ ≡ κ² mod 16, at {sum(1 for w in wit.values() if w[4])}")
    for cls, (ps, u, k3, n, ok) in sorted(wit.items()):
        print(f"  u = {u}, k₃ ≡ {int(k3) % 2}: 𝔫 over {ps}, ℓ = {n}: {'not reached' if ok else 'REACHED'}")
    rest = sorted({(u, k) for u in heegner49.U for k in (0, 1)} - set(wit))
    print("classes without such a run: " + ", ".join(f"u = {u}, k₃ ≡ {k}" for u, k in rest))


if __name__ == "__main__":
    main()
