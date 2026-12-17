"""Finite check for weights-2-adic.md, Proposition R: each floor F_j of (137) is reached in every class.

For each of the 16 units u and each parity of k₃ it takes the least prime p, with p ≡ 1 (mod 4) at k₃ even and
p ≡ 3 at k₃ odd, split in K = Q(√−7) as 𝔭 = (λ) with λ as in twist.py, where

  - ρ = 0: the 2-Selmer group of E_D over K is E_D[2], by heegner33's 2-descent, D = u w λ;
  - m = 0: D ≡ 1 (mod 8) at each place over 2 where ε_u is unramified.

There δ₀(u) = 0 by (123), and Theorem 1 at (0, j) gives δ_j(u_j) = 0 at every j ≥ 1, u_j = (−1)^j u. The script
prints these 32 witnesses with the bits of λ that ThetaLaws/Weights/Reach137.lean checks, then:

  - m by the class of D against m by the traces of φ_u (heegner43.trace), at every unit, parity and prime below
    3,000;
  - δ₀(u) and δ_j(u_j), j ≤ 4, at each witness, by the values of heegner43 (twist.py and fixedpoint.py).

Controls: in each class, the least prime with ρ ≥ 1 must have δ₀(u) > 0, and the least with ρ = 0 and m ≥ 1, where
there is one, must have δ₁(−u) > 0.

usage: uv run -q --with numpy --with cypari2 --with mpmath --with gmpy2 python proofs/weights-2-adic/reach.py
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))

import mpmath  # noqa: E402

import fixedpoint  # noqa: E402
import heegner33 as H  # noqa: E402
import heegner43  # noqa: E402
import twist  # noqa: E402
from heegner41 import F_U, neg, v2  # noqa: E402
from twist import legtab  # noqa: E402

TOP = 3000
JS = range(5)


def mclass(D, good):
    """good places over 2 where D is not 1 mod 8, from its classes there"""
    return sum(H.cls2(D, pl) != 0 for pl in good)


def delta(name, k3, p, r, j):
    """δ_j at the unit `name` and the prime 𝔫 = (p, z₇ − r), or None at a zero"""
    fam = heegner43.FAMS[name, k3]
    F = heegner43.F
    if j <= 2:
        x = twist.values(F, [p], [r], [fam], j=j)[0]
    else:
        x = abs(fixedpoint.twist_values(F, [p], [r], [fam], j, legtab)[0][0])
    n = int(mpmath.nint(x))
    e = int(("√−7" in name) + k3) % 2 == 0
    floor = 1 + F_U[name][k3] if j == 0 else 1 + j + 1 + e
    return v2(n) - floor if n else None


def main():
    P = twist.Field(7).primes(TOP)
    heegner43.init(P)
    A2, A7 = H.tables()
    U = H.units16()
    nm, bad = 0, 0
    wit, ctl_rho, ctl_m = {}, {}, {}
    for name, x in sorted(U.items()):
        good = heegner43.GOOD[name]
        for k3 in (False, True):
            for p in sorted(P):
                if p % 4 != (3 if k3 else 1):                            # k₃ is the parity of [p ≡ 3 mod 4]
                    continue
                r, A, B = P[p]
                lam = (A, B)
                D = H.km(x, H.twist_unit((lam,), k3)[1])
                mc = mclass(D, good)
                mt = sum(heegner43.trace(heegner43.FAMS[name, k3], (p,), (r,), heegner43.GEN[i]) == -1 for i in good)
                nm += 1
                bad += mc != mt
                rho = (H.selmer((p,), (r,), (lam,), x, k3, A2, A7) - 2) // 2
                key = name, k3
                if rho == 0 and mc == 0:
                    wit.setdefault(key, (p, r, lam, D))
                elif rho > 0:
                    ctl_rho.setdefault(key, (p, r))
                elif mc > 0:
                    ctl_m.setdefault(key, (p, r))
    print(f"m by the class of D against m by the traces of φ_u: {nm - bad} of {nm} agree "
          f"(16 units, 2 parities, primes below {TOP:,})")
    print()
    print("unit | k₃ | p | λ = a + b z₇ | bits a, b, a', b' | dim Sel₂ | classes of D at z₇, z̄₇ | good | m | "
          "δ₀(u) | δ_j(u_j), j = 1..4")
    reached = 0
    for (name, k3), (p, r, lam, D) in sorted(wit.items()):
        bits = []
        for pl in (0, 1):
            v = H.at2(lam, pl) % 8
            bits += [int(v % 4 == 3), int(v in (3, 5))]
        sel = H.selmer((p,), (r,), (lam,), U[name], k3, A2, A7)
        d0 = delta(name, k3, p, r, 0)
        dj = [delta(neg(name) if j % 2 else name, k3, p, r, j) for j in JS if j]
        reached += d0 == 0 and all(d == 0 for d in dj)
        good = "".join("z₇ " if pl == 0 else "z̄₇" for pl in heegner43.GOOD[name]).strip() or "none"
        print(f"{name} | {'odd' if k3 else 'even'} | {p} | {lam[0]} + {lam[1]} z₇ | {bits} | {sel} | "
              f"{H.cls2(D, 0)}, {H.cls2(D, 1)} | {good} | 0 | {d0} | {dj}")
    print(f"witnesses in {len(wit)} of 32 classes; δ₀(u) = 0 and δ_j(u_j) = 0 at j ≤ 4 at {reached} of them")
    print()
    c1 = sum(delta(name, k3, p, r, 0) != 0 for (name, k3), (p, r) in ctl_rho.items())
    c2 = sum(delta(neg(name), k3, p, r, 1) != 0 for (name, k3), (p, r) in ctl_m.items())
    print(f"control, the least prime with ρ ≥ 1: δ₀(u) > 0 in {c1} of {len(ctl_rho)} classes")
    print(f"control, the least prime with ρ = 0 and m ≥ 1: δ₁(−u) > 0 in {c2} of {len(ctl_m)} classes")


if __name__ == "__main__":
    main()
