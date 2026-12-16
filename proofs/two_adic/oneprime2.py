"""(55): the 2-Selmer group of the twist over Q(√−2) at one prime p ≡ 3 mod 8, by 2-isogeny descent.

E_D: y² = x³ + Dx² − 3D²x + D³, D = x₀ π_𝔭 as in Lemma 1, is y² = x(x² + 4Dx + 2D²) after x → x + D, with
T = (0, 0) its one rational point of order 2, as √2 ∉ K. Let φ: E → E', E': Y² = X(X² − 8DX + 8D²), and φ̂ its
dual. The maps x mod squares on E(K_v) and X mod squares on E'(K_v) compute E/φ̂E' and E'/φE, with T ↦ 2D² ≡ −1
and T' ↦ 8D² ≡ −1, as −2 is a square. The sizes of the two images multiply to |E(K_v)/2| [E'(K_v)[φ̂] : φE(K_v)[2]],
which is 8·2 at √−2 and 2·2 at odd v. So:
  - at 𝔭, both images contain −1, a non-square unit as p ≡ 3 mod 8, so both are {1, −1}: d has even valuation;
  - at √−2 the script finds both images by a search for points and checks that their sizes multiply to 16.
So both Selmer groups lie in ⟨−1, √−2⟩ and depend only on the class of D at √−2, which Lemma 1 fixes up to the
unramified class. If both have dimension 1, the exact sequence
0 → E'[φ̂]/φ(E[2]) → Sel^φ → Sel₂(E) → Sel^φ̂ gives dim Sel₂ ≤ 1 − 1 + 1, so Sel₂ = E_D(K)[2].

usage: uv run -q --with cypari2 python proofs/two_adic/oneprime2.py
"""

import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import bridge                                                           # noqa: E402

pari = bridge.pari
pari("K2 = nfinit(s^2 + 2); Q2 = idealprimedec(K2, 2)[1];")
BASIS = ["-1", "s", "1 + s", "3"]


def red(x):
    return pari(f"lift(Mod({x}, s^2 + 2))")


def sig(x):
    return tuple(int(pari(f"nfhilbert(K2, {x}, {b}, Q2)") == -1) for b in BASIS)


def image(cubic, R=10, T=6):
    """x mod squares on y² = x·cubic(x) over K_√−2, from x = (a + b√−2)√−2^t, closed under products"""
    W = {(0, 0, 0, 0)}
    for t in range(-T, T + 1):
        for a, b in itertools.product(range(-R, R + 1), repeat=2):
            if (a, b) == (0, 0):
                continue
            x = red(f"({a} + {b}*s)*s^({t})")
            rhs = red(f"({x})*({cubic.format(x=f'({x})')})")
            if rhs != 0 and not any(sig(rhs)):
                W.add(sig(x))
    while True:
        new = {tuple(p ^ q for p, q in zip(v, w)) for v in W for w in W}
        if new == W:
            return W
        W = new


def main():
    assert len({sig(red(f"({a} + {b}*s)*s^{e}")) for a in range(1, 8, 2) for b in range(4) for e in (0, 1)}) == 16
    eps = bridge.epsilon2()
    odd = sorted(eps)
    reps = [str(red(f"({a} + {b}*s)*s^{e}")) for a in range(1, 8, 2) for b in range(4) for e in (0, 1)]
    # u = 1, k₃ odd: (y, β) = ε_E(β) at odd β, as in Lemma 1
    cls = {}
    for y in reps:
        if all(int(pari(f"nfhilbert(K2, {y}, {a} + {b}*s, Q2)")) == eps[a, b] for a, b in odd):
            cls.setdefault(sig(y), y)
    assert len(cls) == 2
    units = {"−1": sig("-1"), "√−2": sig("s"), "−√−2": sig("-s")}
    for y in cls.values():
        D = f"({y})"
        W = image(f"{{x}}^2 + 4*{D}*{{x}} + 2*{D}^2")
        Wp = image(f"{{x}}^2 - 8*{D}*{{x}} + 8*{D}^2")
        assert len(W) * len(Wp) == 16, (y, len(W), len(Wp))
        assert units["−1"] in W and units["−1"] in Wp
        dims = [1 + any(units[n] in G for n in ("√−2", "−√−2")) for G in (W, Wp)]
        assert dims == [1, 1], (y, dims)
        print(f"(55) D ≡ {y} at √−2: images of order {len(W)} and {len(Wp)}; Sel^φ̂ and Sel^φ are ⟨−1⟩, so "
              f"Sel₂(E_D/K) = E_D(K)[2]")
    print("# n(p) is odd at every p ≡ 3 mod 8")


if __name__ == "__main__":
    main()
