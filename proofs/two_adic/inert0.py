"""The 2-Selmer group of the S-unit twists at the inert fields where no 𝔭_i splits in L = K(E[2]), as a function of
the local classes of D.

Notation as in laws/heegner35.py. Where n = 0, every 𝔭_i is inert in the cyclic cubic L/K, the local image there is
trivial, and the norm condition forces it, so Sel₂(E_D/K) is the group of α among the {2, √−d}-units of L mod squares
with N(α) a square in K and α in the local images at 2 and √−d. Those images depend only on the classes of D in
K_v*/K_v*², and D = u y with y = σ √−d^v π_𝔫 ≡ 1 or 1 + 4ω mod squares at 2, v = [k₃ odd], and (y/√−d^v) of residue
symbol σ at √−d. So dim Sel₂ is a function of (u, v, σ, the class of y at 2), and the script lists it at all 128
cases per field, then checks the rule of (72), (73), (103)–(107) at n = 0: ρ = 0 exactly where the rule holds, at
both classes at 2. It also checks that ρ ≥ 1 at every case of the 24 classes the table leaves out.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/inert0.py
"""

import itertools
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))

from heegner23 import LAWS, UNITS                                       # noqa: E402
from heegner35 import FIELDS, Descent, apply, kmul, pari                # noqa: E402
from twist import rank2                                                 # noqa: E402

pari.allocatemem(1500 * 10**6)


def sel0(S, D):
    """dim Sel₂(E_D/K) where no 𝔭_i splits in L"""
    G = list(S.base)
    rows = [list(r) for r in zip(*[S.norm_bits(a, []) for a in G])]
    apply(rows, S.A2[S.clsK(D, "2")], [S.cls(a, S.loc2) for a in G])
    apply(rows, S.Ad[S.clsK(D, "d")], [[b for loc in S.locd for b in S.cls(a, loc)] for a in G])
    return len(G) - rank2(rows)


def element(S, cl2, cld):
    """a small a + bω of class cl2 at 2 and cld at √−d"""
    for r in range(1, 200):
        for a, b in itertools.product(range(-r, r + 1), repeat=2):
            if max(abs(a), abs(b)) == r and S.clsK((a, b), "2") == cl2 and S.clsK((a, b), "d") == cld:
                return a, b
    raise AssertionError((cl2, cld))


def rules(d):
    """(u, v) → None (ρ ≥ 1 at every case) or the set of σ with ρ = 0, from the table of (72), (73), (103)–(107)"""
    out = {(u, v): None for u in UNITS for v in (0, 1)}
    for law, u, fields, b, c_not, c_eq, sig in LAWS:
        if d in fields:
            for v in (0, 1):
                if v != b:
                    out[u, v] = None if c_not is None else {1, -1}
                else:
                    out[u, v] = {1, -1} if sig[d] is None else {sig[d]}
    return out


def main():
    total = 0
    for d in FIELDS:
        S = Descent(d)
        eta = S.clsK((1, 4), "2")                                       # 1 + 4ω, not a square at 2
        assert eta != 0 and S.clsK((1, 0), "2") == 0
        rule = rules(d)
        for u, v in sorted(rule):
            dims = {}
            for sg, c2 in itertools.product((1, -1), (0, eta)):
                cld = v | (int(sg == -1) << 1)
                y = element(S, c2, cld)
                dims[sg, c2] = sel0(S, kmul(S.c, UNITS[u], y))
                total += 1
            want = rule[u, v]
            for (sg, c2), dim in dims.items():
                assert dim % 2 == 0
                ok = dim == 0 if want is not None and sg in want else dim > 0
                assert ok, (d, u, v, sg, c2, dim, want)
            got = {sg: sorted({dims[sg, c] // 2 for c in (0, eta)}) for sg in (1, -1)}
            what = ("ρ ≥ 1 at every n = 0" if want is None else
                    "ρ = 0 always" if want == {1, -1} else f"ρ = 0 ⟺ σ = {next(iter(want)):+d}")
            print(f"d = {d}, u = {u}, k₃ {'odd' if v else 'even'}: ρ at σ = +1: {got[1]}, at σ = −1: {got[-1]}, "
                  f"over both classes at 2; {what}")
    print(f"# all {total} cases match the rules")


if __name__ == "__main__":
    main()
