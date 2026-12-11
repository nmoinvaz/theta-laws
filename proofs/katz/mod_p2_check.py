"""Mod p² (step 4).  E^{(2)} = E_{k',χ_p} (k' = p k, k = (p-1)/2) ≡ 1 mod p²;  α₂' = Ẽ(τ_p)/(θ3^{p-1} P_p),
α₂^{(2)} = E^{(2)}(τ_p)/(θ3^{p(p-1)} P_p^p), both Gaussian rationals (Galois: ratio character (c/p)^p = (c/p)).
Checks, in Z[i]/𝔓² = Z/p² with i ↦ −b (𝔓 | π̄_p; b² ≡ −1 mod p²):
  (R) α₂^{(2)} ≡ (α₂')^p      [E^{(2)}(τ_p) ≡ Ẽ(τ_p)^p mod 𝔓²]
  (C) p = 1 mod 8:  −(i/π)_4 (A−2B) π_p^{(p+1)/2} α₂^{(2)}/2 ≡ 2^{pm} π_p^{1+p(p-1)} T^{(pm)}   [θ(τ_p) E^{(2)}(τ_p) ≡
  ∂^{pm}Θ(τ_p)]
  (L) p = 1 mod 8:  (A−2B) ≡ −2 (−1)^{(p−1)/8} π_p^{−2m} T^{(pm)}  mod p²  (law (18), first line, with ρ = π_p(i ↦ r̃))
Controls: i ↦ +b; (R) with exponent 1 for p; (C) with the sign flipped; (L) with ρ^{(p−1)/2} dropped."""

import os
import sys
import math
from fractions import Fraction
import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from square import primary, ggcd, tunnell
import taylor
from eis_val import sigma_chi, Etilde
from qcheck import bfor, gauss_rat
from propA_check import sl_mp
import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)


def eis_c_k(p, k):
    B = pari(f"my(k={k},p={p}); p^(k-1)*sum(a=1,p,kronecker(a,p)*subst(bernpol(k),x,a/p))")
    c = pari(f"-2*{k}/({B})")
    return mp.mpf(int(c.numerator())) / int(c.denominator())


def red2(fr, fi, r, p2, p):
    D = math.lcm(fr.denominator, fi.denominator)
    if D % p == 0:
        return None
    return (int(fr * D) + int(fi * D) * r) * pow(D, -1, p2) % p2


def main():
    L = dict(n=0, rat=0, R=0, R_ctl=0, R_exp1=0, C=0, C_ctl=0, C_flip=0, C_n=0, Lw=0, L_ctl=0, Ln=0)
    for p in map(int, sys.argv[1:]):
        b = bfor(p)
        k = (p - 1) // 2
        m = (p - 1) // 4
        p2 = p * p
        x, y = primary(ggcd((b, -1), (p, 0)))
        dps = int(__import__("os").environ.get("DPS", 40 * p + 100))
        mp.mp.dps = dps
        tau = mp.mpc(b, 1) / (2 * p * p)
        N = int((dps + 5) * 2.31 / (2 * mp.pi / (2 * p * p))) + 10
        E1 = Etilde(tau, eis_c_k(p, k), sigma_chi(N, p, k))
        E2 = Etilde(tau, eis_c_k(p, p * k), sigma_chi(N, p, p * k))
        th3 = mp.jtheta(3, 0, mp.e ** (-mp.pi))
        pi_c = mp.mpc(x, y)
        P = mp.mpf(1)
        for a in range(1, k + 1):
            P *= sl_mp(mp.mpf(a) / pi_c)
        a1 = E1 / (th3 ** (p - 1) * P)
        a2 = E2 / (th3 ** (p * (p - 1)) * P**p)
        f1r, f1i, e1 = gauss_rat(a1, dps)
        f2r, f2i, e2 = gauss_rat(a2, dps)
        good = e1 < mp.mpf(10) ** -(dps // 2) and e2 < mp.mpf(10) ** -(dps // 2)
        L["n"] += 1
        L["rat"] += good
        AB, _ = tunnell(p)
        Tfull = None
        if p % 8 == 1:
            top = p * m
            Tfull = taylor.exact(top, Fraction(1, 2), Fraction(1, 2), 0, taylor.LOG3)[top]
        for s_, tag in ((-1, ""), (1, "_ctl")):
            r = s_ * b % p2
            A1, A2 = red2(f1r, f1i, r, p2, p), red2(f2r, f2i, r, p2, p)
            if A1 is None or A2 is None:
                print("  not integral at the prime", s_)
                continue
            L["R" + tag] += A2 == pow(A1, p, p2)
            if s_ == -1:
                L["R_exp1"] += A2 == A1 % p2
            pim = (x + y * r) % p2
            if Tfull is not None:
                T = Tfull.numerator * pow(Tfull.denominator, -1, p2) % p2
                sgn4 = (-1) ** (m // 2)
                lhs = -sgn4 * AB * pow(pim, (p + 1) // 2, p2) * A2 * pow(2, -1, p2) % p2
                rhs = pow(2, p * m, p2) * pow(pim, 1 + p * (p - 1), p2) * T % p2
                L["C" + tag] += lhs == rhs
                if s_ == -1:
                    L["C_n"] += 1
                    L["C_flip"] += (-lhs) % p2 == rhs and AB % p2 != 0
                    lw = (-2 * (-1) ** (m // 2) * pow(pim, -2 * m, p2) * T) % p2
                    L["Lw"] += (AB - lw) % p2 == 0
                    L["Ln"] += 1
                    L["L_ctl"] += (AB - (-2 * (-1) ** (m // 2) * T)) % p2 == 0
        print(
            f"p={p} b={b} A−2B={AB} rational={good}  (R) {L['R']}/{L['n']}  "
            f"(C) {L['C']}/{max(L['C_n'], 1)}  (L) {L['Lw']}/{max(L['Ln'], 1)}",
            flush=True,
        )
    n = L["n"]
    print(
        f"rational {L['rat']}/{n}; (R) E^(2) ≡ E^p mod 𝔓²: {L['R']}/{n}, other prime {L['R_ctl']}, "
        f"exponent 1: {L['R_exp1']}"
    )
    print(
        f"(C) comparison mod p²: {L['C']}/{L['C_n']}, other prime {L['C_ctl']}, sign flipped {L['C_flip']}; "
        f" (L) law (18) line 1 with ρ=π_p: {L['Lw']}/{L['Ln']}, without ρ^(−2m): {L['L_ctl']}"
    )


if __name__ == "__main__":
    main()
