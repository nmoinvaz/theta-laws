"""Export the PARI tables of proofs/two_adic/{inert0,inert1,inert2}.py to Lean, for ThetaLaws/TwoAdic.

Each table is what the scripts compute with PARI: the Hilbert symbol and the action of σ on the classes at the prime 𝔔
of L over 2, the classes of the generators, the local images at 2 and √−d, and the classes of θ − σθ, of w, of the unit
υ of (64) and of the α of G_d. It also exports Ψ of inert1.py (Psi.dim) at every case, which Lean checks its own Ψ
against. The script asserts that the Hilbert symbol is bilinear and σ linear on the 256 classes,
so that the 8 × 8 tables carry them, and that each class map is additive where Lean uses XOR.

usage: uv run -q --with numpy --with cypari2 python lean/scripts/two_adic_tables.py \
           lean/ThetaLaws/TwoAdic/InertData.lean
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "laws"))
sys.path.insert(0, os.path.join(HERE, "..", "..", "proofs", "two_adic"))

from heegner23 import UNITS                                             # noqa: E402
from inert1 import enc                                                  # noqa: E402
from inert2 import Psi2, classes, units                                 # noqa: E402

W_ORDER = ("1", "-1", "√−d", "-√−d")
U_ORDER = ("1", "−1", "√−d", "−√−d", "2", "−2", "2√−d", "−2√−d")


def parity(x):
    return bin(x).count("1") & 1


def lst(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def tables(d):
    Ph = Psi2(d)
    S = Ph.S
    gram = [sum(Ph.H[1 << i][1 << j] << j for j in range(8)) for i in range(8)]
    for a in range(256):
        row = 0
        for i in range(8):
            if a >> i & 1:
                row ^= gram[i]
        assert all(Ph.H[a][b] == parity(row & b) for b in range(256))
    sig = [Ph.Sg[1 << i] for i in range(8)]
    for a in range(256):
        v = 0
        for i in range(8):
            if a >> i & 1:
                v ^= sig[i]
        assert Ph.Sg[a] == v
    assert len(Ph.base) == 7
    norm = [enc(nb[:3]) for nb in Ph.norm_base]
    assert all(nb[3] == 0 for nb in Ph.norm_base)
    dbase = [enc(x) for x in Ph.d_base]
    img2 = [sorted(enc(w) for w in S.W2[c]) for c in range(16)]
    imgd = [sorted(enc(w) for w in S.Wd[c]) for c in range(4)]
    eta = S.clsK((1, 4), "2")
    assert S.clsK((1, 0), "2") == 0 and eta != 0
    out = dict(d=d, gram=gram, sig=sig, perm=Ph.perm, cBase=Ph.c_base, dBase=dbase, vBase=Ph.v_base, normBase=norm,
               img2=img2, imgD=imgd, cBeta=[Ph.c_beta[e] for e in range(3)], cW=[Ph.c_w[w] for w in W_ORDER],
               eta2=eta)
    # inert0: the classes of the eight units at 2 and √−d, additive with those of y
    u2 = [S.clsK(UNITS[u], "2") for u in U_ORDER]
    ud = [S.clsK(UNITS[u], "d") for u in U_ORDER]
    from heegner35 import kmul
    from inert0 import element
    for (u, x) in UNITS.items():
        for c2 in (0, eta):
            for cld in range(4):
                y = element(S, c2, cld)
                D = kmul(S.c, x, y)
                i = U_ORDER.index(u)
                assert S.clsK(D, "2") == u2[i] ^ c2 and S.clsK(D, "d") == ud[i] ^ cld
    out.update(u2=u2, ud=ud)
    # inert1: υ; inert2: α, h, −1, 1 + 4ω, the units
    Ph.ups = Ph.ups if d in (43, 163) else [0, 0, 0]
    out["ups"] = list(Ph.ups)
    Ph.alq = Ph.quartic()
    Ph.hc = Ph.h_class()
    classes(Ph)
    out["alq"] = [c for c, _ in Ph.alq]
    out["alqV"] = [v for _, v in Ph.alq]
    out["hK"] = Ph.hK
    out["m1"] = Ph.m1
    U = units(Ph)
    out["unitC"] = [c for c, _, _ in U]
    out["unitB"] = [enc(b) for _, b, _ in U]
    out["unitS"] = [cs for _, _, cs in U]
    BS = ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1))
    tab = []
    for c in range(0, 256, 2):
        dims = [Ph.dim(c, list(b), s_, X, w, tau) for b in BS for s_ in (0, 1) for X in (0, 1) for w in W_ORDER
                for tau in (0, 1)]
        assert all(x < 16 for x in dims)
        tab.append(sum(x << (4 * i) for i, x in enumerate(dims)))
    out["psiTab"] = tab
    return out


OUT = []


def print(*args):
    OUT.append(" ".join(str(a) for a in args))


def emit(t):
    d = t["d"]
    print(f"/-- the PARI tables at d = {d} -/")
    print(f"def tables{d} : InertTables where")
    print(f"  d := {d}")
    for k in ("gram", "sig", "perm", "cBase", "dBase", "normBase", "cBeta", "cW", "ups", "u2", "ud", "alq", "unitC",
              "unitB", "unitS"):
        print(f"  {k} := {lst(t[k])}")
    print(f"  vBase := {lst(lst(v) for v in t['vBase'])}")
    print(f"  alqV := {lst(lst(v) for v in t['alqV'])}")
    print(f"  img2 := {lst(lst(w) for w in t['img2'])}")
    print(f"  imgD := {lst(lst(w) for w in t['imgD'])}")
    for k in ("eta2", "hK", "m1"):
        print(f"  {k} := {t[k]}")
    print()
    print(f"/-- `Ψ` of `inert1.py` (`Psi.dim`) at d = {d}: entry `c/2` holds the 128 cases of `c` as 4-bit digits, "
          "in the")
    print("order of `allCases` -/")
    print(f"def psiTab{d} : List Nat := {lst(t['psiTab'])}")
    print()


def main():
    print("import ThetaLaws.TwoAdic.Inert")
    print()
    print("/-!")
    print("# PARI tables at the inert fields")
    print()
    print("Generated by `lean/scripts/two_adic_tables.py` from the `Descent` of `laws/heegner35.py` and the classes")
    print("of `proofs/two_adic/inert1.py` and `inert2.py`. Do not edit by hand.")
    print("-/")
    print()
    print("namespace ThetaLaws.TwoAdic")
    print()
    for d in (11, 19, 43, 67, 163):
        emit(tables(d))
    print("end ThetaLaws.TwoAdic")
    with open(sys.argv[1], "w") as f:
        f.write("\n".join(OUT) + "\n")


if __name__ == "__main__":
    main()
