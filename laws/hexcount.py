"""Law 29: L(E^(d), 1) for every squarefree d, E^(d): y² = x³ + d³, by ternary counts.

Count (x, y, z) ∈ Z³ with

    I(m): m = x² + y² + 36z²    J(m): m = x² + 4y² + 9z²    K(m): m = x² + 9y² + 16z²

Let Ω = 6π·θ₄(√−3)²/√(9 + 6√3) = √3·Γ(1/3)³/(2^(4/3)·π) = 4.20654…, the real period of y² = x³ + 1, and c₂ = 3
if d ≡ 1 mod 8 and c₂ = 1 otherwise. For d ≠ 1 squarefree and prime to 3, with (|d|/3) = ±1:

    (29) L(E^(d), 1) = c₂·Ω·(J(d) − 2K(d))²/(4·(3 − (d/3))·√d)                at d > 0, d ≡ 1 mod 4
         L(E^(d), 1) = Ω·(I(|d|) − J(|d|))²/(4√3·(3 − (|d|/3))·√|d|)         at d < 0, d ≢ 1 mod 4
         L(E^(d), 1) = 0                                                        at the other d
         L(E^(3d), 1) = L(E^(−d), 1)

At d = p ≡ 1 mod 12 prime, the first line is |θ(τ)|² of (9) with (28). At d = −2p it gives
(I(2p) − J(2p))² = (J′ − 3K′)² with the J′, K′ of (28).

At d = 1 the first line fails: L(E, 1) = Ω/6. The script takes L(E^(d), 1) from PARI's ellL1 at every squarefree
d ≠ 1 with |d| < max, and its root number from ellrootno where the third line applies.

Controls: the first line without c₂; the second line with 3 − (|d|/3) = 4 throughout; the second line with
J(|d|) − 2K(|d|) for I(|d|) − J(|d|) and √3 dropped.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/hexcount.py [--max 6000]
"""

import argparse
import math
from collections import Counter

import cypari2

from hexagon import T4
from hexsign_count import count

pari = cypari2.Pari(sizemax=4 * 10**9)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=6000)
    args = ap.parse_args()
    om = float(pari("real(ellinit([0, 0, 0, 0, 1]).omega[1])"))
    om_closed = math.sqrt(3) * math.gamma(1 / 3) ** 3 / (2 ** (4 / 3) * math.pi)
    om_theta = 6 * math.pi * T4 ** 2 / math.sqrt(9 + 6 * math.sqrt(3))
    c = Counter()
    for a in range(1, args.max):
        if not pari.issquarefree(a):
            continue
        for d in (a, -a) if a > 1 else (-1,):
            E = pari.ellinit([0, 0, 0, 0, d ** 3])
            L = float(pari.ellL1(E, 0))
            if d % 3 == 0:
                c["n3"] += 1
                c["l3"] += abs(L - float(pari.ellL1(pari.ellinit([0, 0, 0, 0, (-d // 3) ** 3]), 0))) < 1e-9
                continue
            m = abs(d)
            unit = om / math.sqrt(m)
            s = 4 if m % 3 == 2 else 2                                  # 3 − (|d|/3)
            multi = len(pari.factor(m)[0]) > 1
            if d > 0 and d % 4 == 1:
                c2 = 3 if d % 8 == 1 else 1
                v = count(m, 4, 9) - 2 * count(m, 9, 16)
                c["n1"] += 1
                c["m1"] += multi
                c["z1"] += v == 0
                c["l1"] += abs(L - c2 * om * v * v / (4 * s * math.sqrt(m))) < 1e-9 * unit
                c["c1"] += abs(L - om * v * v / (4 * s * math.sqrt(m))) < 1e-9 * unit
            elif d < 0 and d % 4 != 1:
                v = count(m, 1, 36) - count(m, 4, 9)
                J = count(m, 4, 9) - 2 * count(m, 9, 16)
                c["n2"] += 1
                c["m2"] += multi
                c["e2"] += m % 2 == 0
                c["z2"] += v == 0
                c["l2"] += abs(L - om * v * v / (4 * math.sqrt(3) * s * math.sqrt(m))) < 1e-9 * unit
                c["c2t"] += abs(L - om * v * v / (16 * math.sqrt(3) * math.sqrt(m))) < 1e-9 * unit
                c["c2j"] += abs(L - om * J * J / (4 * s * math.sqrt(m))) < 1e-9 * unit
            else:
                c["n0"] += 1
                c["l0"] += abs(L) < 1e-12 * unit
                c["w0"] += int(pari.ellrootno(E)) == -1
    print(f"# squarefree d ≠ 1 with |d| < {args.max:,}; Ω from PARI {om:.15f}, from Γ(1/3) {om_closed:.15f}, "
          f"from θ₄(√−3) {om_theta:.15f}")
    print(f"(29) d > 0, d ≡ 1 mod 4: L = c₂·Ω·(J − 2K)²/(4(3 − (d/3))√d) at {c['l1']} of {c['n1']} "
          f"({c['m1']} composite, zero at {c['z1']}); without c₂ (control) at {c['c1']}")
    print(f"(29) d < 0, d ≢ 1 mod 4: L = Ω·(I − J)²/(4√3·(3 − (|d|/3))·√|d|) at {c['l2']} of {c['n2']} "
          f"({c['m2']} composite, {c['e2']} even, zero at {c['z2']}); with 3 − (|d|/3) = 4 (control) at "
          f"{c['c2t']}; with J − 2K and no √3 (control) at {c['c2j']}")
    print(f"(29) the other d prime to 3: L = 0 at {c['l0']} of {c['n0']}, root number −1 at {c['w0']}")
    print(f"(29) L(E^(3d), 1) = L(E^(−d), 1) at {c['l3']} of {c['n3']}")


if __name__ == "__main__":
    main()
