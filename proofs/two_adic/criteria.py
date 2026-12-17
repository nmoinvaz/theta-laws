"""The local facts the pairing Lean library cites, checked as it states them.

lean/ThetaLaws/Pairing does not construct ℤ₂ or ℤ₂[√−2]. `Local` (Model.lean), `Z2Place` (Two.lean) and `AtZ`,
`AtZb` (Bridge67.lean) state the facts used about them, with each Hilbert symbol on units given by a finite
criterion: a mask of the residues that are norms. Lean proves each mask is the set of norms (`masks_ok`, `lMaskOK`,
`wMask_ok`); the cited part is that the norm set is the kernel of the Hilbert symbol. If a criterion were wrong, the
real fields would not satisfy the structure and the theorems on it could hold vacuously. This script reads the masks
from the Lean source and compares them with PARI's Hilbert symbols at every class and at several lifts of it:

1. `Local.hil_unit`: (±ν, u)_ν in K_ν = ℚ₂(√−2) against `nuMask`, `mnuMask` at the units mod ν⁵.
2. `Local.hilL_unit`: (σ, β)_w in L_w, σ² = εν, against `lMask ε` at the units β mod σ⁹.
3. `AtZ.hilW_unit`, `AtZb.hilW_unit`: (γσ, β)_w in M_w = ℚ₂(√s), s² = −7, at z₇ and z̄₇, against `wMask`.
4. `Z2Place.hil_val`: Serre's formula for the Hilbert symbol of ℚ₂ against PARI's.
5. `Local.hensel`, `Z2Place.hensel`: square roots lifted digit by digit, with the congruences the fields state.

Each part also runs a corrupted copy that must fail.

usage: uv run -q --with cypari2 python proofs/two_adic/criteria.py
"""

import itertools
import re
from pathlib import Path

import cypari2

pari = cypari2.Pari()
LEAN = Path(__file__).resolve().parents[2] / "lean" / "ThetaLaws" / "Pairing"


def hexes(text, pattern):
    return [int(h, 16) for h in re.findall(pattern, text)]


ZN = (LEAN / "Zn.lean").read_text()
NU_MASK, = hexes(ZN, r"def nuMask : Nat := (0x[0-9a-f]+)")
MNU_MASK, = hexes(ZN, r"def mnuMask : Nat := (0x[0-9a-f]+)")
L_MASK = dict(zip((1, -1), re.search(r"if ε = 1 then (0x[0-9a-f]+) else (0x[0-9a-f]+)",
                                     (LEAN / "Lw.lean").read_text()).groups()))
L_MASK = {e: int(h, 16) for e, h in L_MASK.items()}
W_MASK = {zb: int(re.search(rf"\| {name} => (0x[0-9a-f]+)", (LEAN / "Local67.lean").read_text()).group(1), 16)
          for zb, name in ((False, "false"), (True, "true"))}


def bit(m, k):
    return 1 if (m >> k) & 1 else -1


def key5(a, b):
    return (a % 8) * 4 + b % 4


LIFTS = [(0, 0), (1, 0), (0, 1), (-1, 2), (3, -1)]


def part1():
    K = pari.nfinit(pari("y^2 + 2"))
    v = pari.idealprimedec(K, 2)[0]
    n, bad, ctrl = 0, 0, 0
    for a, b in itertools.product(range(1, 8, 2), range(4)):
        for i, j in LIFTS:
            u = pari(f"{a + 8 * i} + {b + 4 * j}*y")
            for sign, mask, other in ((1, NU_MASK, MNU_MASK), (-1, MNU_MASK, NU_MASK)):
                h = int(pari.nfhilbert(K, pari(f"{sign}*y"), u, v))
                n += 1
                bad += h != bit(mask, key5(a, b))
                ctrl += h != bit(other, key5(a, b))
    return n, bad, ctrl


def part2():
    L = pari.nfinit(pari("x^4 + 2"))
    w = pari.idealprimedec(L, 2)[0]
    assert int(w[2]) == 4
    n, bad, ctrl = 0, 0, 0
    for eps in (1, -1):
        for a0, a1, c0, c1 in itertools.product(range(1, 8, 2), range(4), range(4), range(4)):
            k = key5(a0, a1) * 16 + (c0 % 4) * 4 + c1 % 4
            for (i, j), (g, h) in zip(LIFTS, LIFTS[::-1]):
                b0 = f"({a0 + 8 * i} + {a1 + 4 * j}*{eps}*x^2)"
                b1 = f"({c0 + 4 * g} + {c1 + 4 * h}*{eps}*x^2)"
                s = int(pari.nfhilbert(L, pari("x"), pari(f"{b0} + {b1}*x"), w))
                n += 1
                bad += s != bit(L_MASK[eps], k)
                ctrl += s != bit(L_MASK[-eps], k)
    return n, bad, ctrl


def part3():
    M = pari.nfinit(pari("x^4 + 7"))
    zM = pari("(x^2 + 1)/2")
    gs = pari("Mod((4*(1 - (x^2 + 1)/2) + ((x^2 + 1)/2)^3 + x*((x^2 + 1)/2)^4) * x, x^4 + 7)")
    W2 = pari.idealprimedec(M, 2)
    wz = W2[0] if int(pari.nfeltval(M, zM, W2[0])) > 0 else W2[1]
    wb = W2[1] if int(pari.nfeltval(M, zM, W2[0])) > 0 else W2[0]
    n, bad, ctrl = 0, 0, 0
    for zb, w, gen in ((False, wz, "x"), (True, wb, "(1 + x)/2")):
        for b0, b1 in itertools.product(range(8), range(8)):
            lam = b0 * b0 - 75 * b1 * b1 if not zb else b0 * b0 + b0 * b1 + 19 * b1 * b1
            if lam % 2 == 0:
                continue
            for i, j in LIFTS:
                s = int(pari.nfhilbert(M, gs, pari(f"{b0 + 8 * i} + {b1 + 8 * j}*{gen}"), w))
                n += 1
                bad += s != bit(W_MASK[zb], 8 * b0 + b1)
                ctrl += s != bit(W_MASK[not zb], 8 * b0 + b1)
    return n, bad, ctrl


def sgn(e):
    return 1 if e % 2 == 0 else -1


def eps(u):
    return 1 if u % 4 == 3 else 0


def omg(u):
    return 1 if u % 8 in (3, 5) else 0


def part4():
    n, bad, ctrl = 0, 0, 0
    for a, b in itertools.product(range(4), range(4)):
        for u, w in itertools.product(range(-31, 32, 2), range(-15, 16, 2)):
            h = int(pari.hilbert(2 ** a * u, 2 ** b * w, 2))
            n += 1
            bad += h != sgn(eps(u % 4) * eps(w % 4) + a * omg(w % 8) + b * omg(u % 8))
            ctrl += h != sgn(eps(u % 4) * eps(w % 4) + a * omg(u % 8) + b * omg(w % 8))
    return n, bad, ctrl


# ℤ[ν] mod ν^N as pairs, ν² = −2
def zmul(x, y):
    return (x[0] * y[0] - 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def zred(k, x):
    return (x[0] % 2 ** ((k + 1) // 2), x[1] % 2 ** (k // 2))


def zpow(j):
    r = (1, 0)
    for _ in range(j):
        r = zmul(r, (0, 1))
    return r


def zroot(u, t, k, top):
    """r ≡ t (mod ν^(k−2)) with r² ≡ u (mod ν^top), lifted one ν-digit at a time, or None"""
    r = t
    for m in range(k - 2, top - 2):
        if zred(m + 2, zmul(r, r)) != zred(m + 2, u):
            return None
        d = zpow(m)
        r2 = (r[0] + d[0], r[1] + d[1])
        if zred(m + 3, zmul(r, r)) != zred(m + 3, u):
            r = r2
    return r if zred(top, zmul(r, r)) == zred(top, u) else None


def part5():
    top = 40
    n, bad, ctrl, sharp = 0, 0, 0, 0
    for k in range(5, 12):
        for t in [(a, b) for a in range(1, 2 ** ((k + 1) // 2), 2) for b in range(2 ** (k // 2))][::5]:
            for wv in ((1, 0), (0, 1), (3, 5), (-7, 2)):
                e = zmul(zpow(k), wv)
                u = (t[0] * t[0] - 2 * t[1] * t[1] + e[0], 2 * t[0] * t[1] + e[1])
                r = zroot(u, t, k, top)
                n += 1
                bad += r is None or zred(k - 2, r) != zred(k - 2, t)
                neg = None if r is None else (-r[0], -r[1])
                ctrl += r is not None and zred(k - 1, r) != zred(k - 1, t) and zred(k - 1, neg) != zred(k - 1, t)
    # k = 4 is too weak: 5 ≡ 1 (mod ν⁴) is not a square mod ν⁸
    sharp = all(zred(8, zmul(x, x)) != (5 % 16, 0) for x in itertools.product(range(16), range(16)))
    # ℤ₂: u ≡ 4^j t² (mod 2^k), 2j + 3 ≤ k, has a root ≡ 2^j t (mod 2^(k−j−1)); PARI's root is the other up to sign
    m, bad2, ctrl2 = 0, 0, 0
    for k in range(3, 14):
        for j in range((k - 3) // 2 + 1):
            for t in range(1, 2 ** k, 2)[::3]:
                for wv in (1, 3, -5):
                    u = 4 ** j * t * t + 2 ** k * wv
                    r = int(pari(f"truncate(sqrt({u} + O(2^80)))"))
                    m += 1
                    q, q2 = 2 ** (k - j - 1), 2 ** (k - j)
                    bad2 += (r * r - u) % 2 ** 60 != 0 or ((r - 2 ** j * t) % q != 0 and (r + 2 ** j * t) % q != 0)
                    ctrl2 += (r - 2 ** j * t) % q2 != 0 and (r + 2 ** j * t) % q2 != 0
    return n, bad, ctrl, sharp, m, bad2, ctrl2


if __name__ == "__main__":
    n, bad, ctrl = part1()
    print(f"1. Local.hil_unit: (±ν, u)_ν at the 16 units mod ν⁵, {n} lifts: {bad} disagree with nuMask, mnuMask; "
          f"control, the masks swapped: {ctrl} disagree")
    assert bad == 0 and ctrl > 0
    n, bad, ctrl = part2()
    print(f"2. Local.hilL_unit: (σ, β)_w at the 256 units mod σ⁹ for ε = ±1, {n} lifts: {bad} disagree with lMask; "
          f"control, the other ε: {ctrl} disagree")
    assert bad == 0 and ctrl > 0
    n, bad, ctrl = part3()
    print(f"3. AtZ, AtZb.hilW_unit: (γσ, β)_w at the units mod 8 at z₇ and z̄₇, {n} lifts: {bad} disagree with wMask; "
          f"control, the places swapped: {ctrl} disagree")
    assert bad == 0 and ctrl > 0
    n, bad, ctrl = part4()
    print(f"4. Z2Place.hil_val: (2^a u, 2^b w)_2 for a, b < 4 and {n} pairs: {bad} disagree with Serre's formula; "
          f"control, ω(u) and ω(w) swapped: {ctrl} disagree")
    assert bad == 0 and ctrl > 0
    n, bad, ctrl, sharp, m, bad2, ctrl2 = part5()
    print(f"5. Local.hensel: {n} cases u ≡ t² (mod ν^k), 5 ≤ k < 12: {bad} without a root ≡ t (mod ν^(k−2)) to ν⁴⁰; "
          f"control, mod ν^(k−1): {ctrl} cases fail; k = 4 too weak (5 is not a square): {sharp}")
    print(f"   Z2Place.hensel: {m} cases u ≡ 4^j t² (mod 2^k), 2j + 3 ≤ k < 14: {bad2} without a root "
          f"≡ 2^j t (mod 2^(k−j−1)) in PARI's ℚ₂; control, mod 2^(k−j): {ctrl2} cases fail")
    assert bad == 0 and ctrl > 0 and sharp and bad2 == 0 and ctrl2 > 0
    print("every cited criterion agrees with PARI's Hilbert symbol; each corrupted copy fails")
