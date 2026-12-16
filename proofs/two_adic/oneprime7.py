"""The 2-Selmer group of the S-unit twists at d = 7 over one prime, at every class of λ at the places over 2.

Notation as in laws/heegner33.py: 𝔭 = (λ), (λ/√−7) = 1, D = u w λ. At k = 1 every row of the descent is a function
of the classes of λ in K_v*/K_v*² at v = z₇, z̄₇, √−7. The local images at those places depend on the class of D,
and every Legendre symbol at 𝔭 that enters is that of a {2, 7}-unit, which Hilbert reciprocity makes a product of
symbols at z₇, z̄₇ and √−7. At √−7 the class of λ is fixed by (λ/√−7) = 1, so dim Sel₂ is a function of the two
classes of λ in Q₂*/Q₂*², 16 in all, and of u. The script finds one prime for each class and prints
ρ = (dim Sel₂ − 2)/2 there for all 16 units. At p ≡ 3 mod 4 and u = 1 this is (52) and the parity in (53):
ρ = 0 at every class, so H(p) = U(p) is odd.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/oneprime7.py
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))

import heegner33 as H                                                   # noqa: E402
import twist                                                            # noqa: E402

Q2 = {0: "1", 1: "3", 2: "5", 3: "7"}


def main():
    A2, A7 = H.tables()
    F = twist.Field(7)
    P = F.primes(20000)
    H.init(P)
    units = H.units16()
    reps, seen = {}, {}
    for p, (r, A, B) in sorted(P.items()):
        lam = (A, B)
        key = (H.cls2(lam, 0) >> 1, H.cls2(lam, 1) >> 1)
        reps.setdefault(key, (p, r, lam))
        seen.setdefault(key, []).append((p, r, lam))
    assert len(reps) == 16
    # control: ρ is the same at the first 20 primes of each class
    agree = 0
    for key, work in seen.items():
        vals = {tuple(H.selmer((p,), (r,), (lam,), u, p % 4 == 3, A2, A7) for u in units.values())
                for p, r, lam in work[:20]}
        assert len(vals) == 1, key
        agree += min(20, len(work))
    ok52 = 0
    for key, (p, r, lam) in sorted(reps.items()):
        k3 = p % 4 == 3
        rho = {}
        for name, u in units.items():
            dim = H.selmer((p,), (r,), (lam,), u, k3, A2, A7)
            assert dim % 2 == 0 and dim >= 2
            rho[name] = (dim - 2) // 2
        if k3:
            assert rho["1"] == 0
            ok52 += 1
        print(f"λ ≡ {Q2[key[0]]}, {Q2[key[1]]} mod squares at z₇, z̄₇ (p = {p} ≡ {p % 8} mod 8): ρ by unit "
              + ", ".join(f"{n} {v}" for n, v in rho.items()))
    print(f"# u = 1, p ≡ 3 mod 4: ρ = 0 at all {ok52} classes; control: the 16 values agree within each class "
          f"at all {agree} primes tried")


if __name__ == "__main__":
    main()
