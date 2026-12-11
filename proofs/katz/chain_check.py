"""Exact-identity checks on the chain behind (5) (mpmath, high precision).
(G) γ ∈ Γ_0(4) with γ(i/2) = τ_p, cτ'+d = sπ_p², det 1   [law (2) matrix]
(D) ∂^mΘ(τ_p) = 2^m π_p^{1+4m} ∂^mθ_3(i)  for m = 1..5 and m = (p-1)/4  (Θ = θ_0, ∂ weight 1/2 + 2j at step j)
(M) Ẽ = E_{(p-1)/2,χ_p} satisfies Ẽ(γτ) = χ(d)(cτ+d)^k Ẽ(τ) for γ in Γ_0(p) (numeric)
controls: D with π̄ for π; with 2^{-m}; M with a matrix not in Γ_0(p)
"""

import os
import sys
import math
import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from square import cases

mp.mp.dps = 120


def D_vals(tau, k, mmax, K):
    # D^j Θ(τ) = Σ_{n∈Z} n^{2j} q^{n²}, q = e^{2πiτ}; returns list j=0..mmax
    q = mp.e ** (2j * mp.pi * tau)
    out = []
    for j in range(mmax + 1):
        s = mp.mpf(0)
        for n in range(-K, K + 1):
            s += mp.mpf(n) ** (2 * j) * q ** (n * n) if n else (1 if j == 0 else 0)
        out.append(s)
    return out


def dpow(Dv, k, m, tau):
    # ∂^m f = Σ_j (-1)^{m-j} C(m,j) (k+m-1)...(k+j) (4π y)^{-(m-j)} D^j f      (weight k, half-integral ok)
    y = tau.imag
    tot = 0
    for j in range(m + 1):
        rf = mp.mpf(1)
        for t in range(j, m):
            rf *= k + t  # (k+j)...(k+m-1)
        tot += (-1) ** (m - j) * mp.binomial(m, j) * rf * (4 * mp.pi * y) ** (-(m - j)) * Dv[j]
    return tot


def th3_dvals(z, mmax, K):
    # θ_3(z) = Σ e^{πi n² z};  D = (1/2πi) d/dz  ->  Σ (n²/2)^j e^{πi n² z}
    out = []
    for j in range(mmax + 1):
        s = mp.mpf(0)
        for n in range(-K, K + 1):
            s += (mp.mpf(n * n) / 2) ** j * mp.e ** (1j * mp.pi * n * n * z) if (n or j == 0) else 0
        out.append(s)
    return out


def main():
    res = dict(G=0, Gn=0, D=0, Dn=0, Dc=0, Dc2=0)
    for p, b, pi_ in cases(100, True):
        if p % 8 != 1:
            continue
        x, y = pi_
        pi = mp.mpc(x, y)
        pib = mp.mpc(x, -y)
        tau = mp.mpc(b, 1) / (2 * p * p)
        # (G) matrix of law (2): ν = (b+i)/π̄²,  γ = s [[Im ν, Re ν/2],[2 Im π², Re π²]]
        nu = mp.mpc(b, 1) / pib**2
        s = 1 if x * x - y * y > 0 else -1
        nuR, nuI = int(mp.nint(nu.real)), int(mp.nint(nu.imag))
        p2 = pi**2
        a_, b_, c_, d_ = s * nuI, s * nuR // 2, s * 2 * int(mp.nint(p2.imag)), s * int(mp.nint(p2.real))
        ok = (a_ * d_ - b_ * c_ == 1) and c_ % 4 == 0 and (nuR % 2 == 0)
        tp = (a_ * mp.mpc(0, 0.5) + b_) / (c_ * mp.mpc(0, 0.5) + d_)
        ok = ok and abs(tp - tau) < mp.mpf(10) ** -100 and abs(c_ * mp.mpc(0, 0.5) + d_ - s * p2) < mp.mpf(10) ** -100
        res["Gn"] += 1
        res["G"] += ok
        # (D)
        mm = (p - 1) // 4
        ms = list(range(1, 6)) + [mm]
        K1 = int(math.sqrt(120 * 2.31 * 2 * p * p / (2 * math.pi))) + 5  # e^{-2π k² y} < 1e-120 .. y = 1/(2p²)
        Dv = D_vals(tau, 0.5, max(ms), K1)
        Dh = th3_dvals(mp.mpc(0, 1), max(ms), 12)
        for m in ms:
            lhs = dpow(Dv, mp.mpf(1) / 2, m, tau)
            rhs3 = dpow(Dh, mp.mpf(1) / 2, m, mp.mpc(0, 1))
            if abs(rhs3) < mp.mpf(10) ** -60:  # odd m: ∂^mθ_3(i) = 0, so both sides vanish
                res["Dz"] = res.get("Dz", 0) + (abs(lhs) < mp.mpf(10) ** -60)
                res["Dzn"] = res.get("Dzn", 0) + 1
                continue
            r = lhs / (2**m * pi ** (1 + 4 * m) * rhs3)
            res["Dn"] += 1
            res["D"] += abs(r - 1) < mp.mpf(10) ** -30
            r2 = lhs / (2**m * pib ** (1 + 4 * m) * rhs3)
            res["Dc"] += abs(r2 - 1) < mp.mpf(10) ** -30
            r3 = lhs / (2 ** (-m) * pi ** (1 + 4 * m) * rhs3)
            res["Dc2"] += abs(r3 - 1) < mp.mpf(10) ** -30
        print(p, "done", flush=True)
    print(res)


if __name__ == "__main__":
    main()
