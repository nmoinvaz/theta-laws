"""Comparison (Prop A) and period (Prop B) checked mod 𝔓 with exact (Gaussian rational) algebraic numbers, p ≡ 1 mod 8.

Notation: τ_p, π_p primary | b − i, P_p = ∏ sl(aϖ/π_p), Ẽ = E_{(p-1)/2, χ_p}, k = (p-1)/2, m = (p-1)/4, 𝔓: i ≡ −b.
  α₂' := Ẽ(τ_p) / (θ₃(i)^{p-1} P_p)        a Gaussian rational (Galois argument: F has twist (c/p))
  Y    := (2πi)^k ∏_{a≤k} t_Λ(a/p) · 2^m θ₃(i)^{p-1} / conj(P_p)    a Gaussian rational
Checks (mod 𝔓, residue field F_p):
  (B)  α₂' ≡ 2^m                                   [(E★′), the period with its sign]
  (B′) Y ≡ 1
  (A)  −(i/π_p)_4 (A−2B) π_p α₂' / 2 ≡ 2^m π_p^p T_{θ₃}(i)   [θ(τ_p)·Ẽ(τ_p) ≡ ∂^mΘ(τ_p), divided by θ₃(i)^p P_p ... ]
Controls: all at i ≡ +b; (A) with the sign of (i/π)_4 flipped; (B) with α₂' replaced by 1/α₂'.
usage: python propA_check.py p ..."""

import os
import sys
import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from square import primary, ggcd, tunnell
from taylor import at_i, LOG3
from eis_val import eis_c, sigma_chi, Etilde
from wp import t_lattice
from qcheck import bfor, gauss_rat


def sl_mp(w):
    x, y = mp.nint(w.real), mp.nint(w.imag)
    v = mp.pi * (w - x - 1j * y)
    q = mp.e ** (-mp.pi)
    t1 = sum((-1) ** n * q ** ((n + mp.mpf(1) / 2) ** 2) * mp.sin((2 * n + 1) * v) for n in range(-30, 30))
    t3 = sum(q ** (n * n) * mp.e ** (2j * n * v) for n in range(-30, 30))
    return (1 - 2 * ((int(x) + int(y)) % 2)) * t1 / t3


def gdivexact(a, g):
    n = g[0] ** 2 + g[1] ** 2
    re, im = a[0] * g[0] + a[1] * g[1], a[1] * g[0] - a[0] * g[1]
    if re % n or im % n:
        return None
    return re // n, im // n


def gmul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def red(fr, fi, g, r, p):
    """value of the Gaussian rational fr + fi·i in the residue field of the prime g | p (i ≡ r mod g); None if g divides
    the denominator more than the numerator"""
    D = fr.denominator * fi.denominator // __import__("math").gcd(fr.denominator, fi.denominator)
    u, v = int(fr * D), int(fi * D)
    e = 0
    while D % p == 0:
        D //= p
        e += 1
    w = (u, v)
    for _ in range(e):
        w = gdivexact(w, g)
        if w is None:
            return None
    gb = (g[0], -g[1])
    gbe = (1, 0)
    for _ in range(e):
        gbe = gmul(gbe, gb)
    den = (gbe[0] + gbe[1] * r) * D % p
    return (w[0] + w[1] * r) * pow(den, -1, p) % p


def main():
    L = dict(n=0, rat=0, B=0, B_ctl=0, B_inv=0, By=0, By_ctl=0, A=0, A_ctl=0, A_flip=0)
    for p in map(int, sys.argv[1:]):
        b = bfor(p)
        k = (p - 1) // 2
        m = (p - 1) // 4
        x, y = primary(ggcd((b, -1), (p, 0)))
        dps = int(__import__("os").environ.get("PROPA_DPS", 60 + 4 * p))
        mp.mp.dps = dps
        tau = mp.mpc(b, 1) / (2 * p * p)
        N = int((dps + 5) * 2.31 / (2 * mp.pi / (2 * p * p))) + 10
        E = Etilde(tau, eis_c(p), sigma_chi(N, p, k))
        th3 = mp.jtheta(3, 0, mp.e ** (-mp.pi))
        varpi = mp.gamma(mp.mpf(1) / 4) ** 2 / (2 * mp.sqrt(2 * mp.pi))
        pi_c = mp.mpc(x, y)
        P = mp.mpf(1)
        for a in range(1, k + 1):
            P *= sl_mp(varpi * a / pi_c) if False else sl_mp(mp.mpf(a) / pi_c)  # sl(ϖ w) with w = a/π_p (sl_mp takes w)
        Pb = mp.conj(P)
        prod_t = mp.mpf(1)
        for a in range(1, k + 1):
            prod_t *= t_lattice(mp.mpf(a) / p, tau)
        a2 = E / (th3 ** (p - 1) * P)
        Y = (2j * mp.pi) ** k * prod_t * 2**m * th3 ** (p - 1) / Pb
        fr2, fi2, e2 = gauss_rat(a2, dps)
        frY, fiY, eY = gauss_rat(Y, dps)
        good = e2 < mp.mpf(10) ** -(dps // 2) and eY < mp.mpf(10) ** -(dps // 2)
        AB, _ = tunnell(p)
        T = at_i(m, p, LOG3)
        sgn4 = (-1) ** (m // 2)  # (i/π_p)_4 = i^m = (−1)^{m/2} for p ≡ 1 mod 8
        L["n"] += 1
        L["rat"] += good
        for s_, tag in ((-1, ""), (1, "_ctl")):
            r = s_ * b % p
            g = (x, -y) if s_ == -1 else (x, y)  # canonical prime π̄ (i ≡ −b) or the control π (i ≡ +b)
            assert (g[0] + g[1] * r) % p == 0
            a2m, Ym = red(fr2, fi2, g, r, p), red(frY, fiY, g, r, p)
            if a2m is None or Ym is None:
                print("  not integral at the prime", s_)
                continue
            pim = (x + y * r) % p
            lhs = (-sgn4 * AB * pim * a2m * pow(2, -1, p)) % p
            rhs = pow(2, m, p) * pow(pim, p, p) * T % p
            L["B" + tag] += a2m == pow(2, m, p)
            L["By" + tag] += Ym == 1
            L["A" + tag] += lhs == rhs
            if s_ == -1:
                L["B_inv"] += pow(a2m, -1, p) == pow(2, m, p)
                L["A_flip"] += (sgn4 * AB * pim * a2m * pow(2, -1, p)) % p == rhs
        print(
            f"p={p} b={b} π=({x},{y}) A−2B={AB} rational={good} α₂'≈({fr2})+({fi2})i  "
            f"(B) {L['B']}/{L['n']} (B′) {L['By']}/{L['n']} (A) {L['A']}/{L['n']}",
            flush=True,
        )
    n = L["n"]
    print(
        f"rational (Galois argument) {L['rat']}/{n}; (B) α₂'≡2^m: {L['B']}/{n}, control i=+b {L['B_ctl']}, "
        f"1/α₂': {L['B_inv']}"
    )
    print(
        f"(B′) Y≡1: {L['By']}/{n}, control {L['By_ctl']};  (A) comparison: {L['A']}/{n}, control i=+b {L['A_ctl']}, "
        f"sign flipped {L['A_flip']}"
    )


if __name__ == "__main__":
    main()
