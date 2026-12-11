"""(M) modularity of Ẽ = E_{k,χ_p}, k = (p-1)/2, on Γ_0(p) with character χ_p; control: a matrix outside Γ_0(p).
(X) X_p = θ(τ_p) Ẽ(τ_p) / ∂^mΘ(τ_p), printed (the claim is X ≡ 1 mod 𝔓, 𝔓 | π̄_p)."""

import os
import sys
import math
import mpmath as mp
import cypari2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from square import cases
from chain_check import D_vals, dpow

pari = cypari2.Pari()
pari.allocatemem(10**9)
mp.mp.dps = 80


def eis_c(p):
    k = (p - 1) // 2
    B = pari(f"my(k={k},p={p}); p^(k-1)*sum(a=1,p,kronecker(a,p)*subst(bernpol(k),x,a/p))")
    c = pari(f"-2*{k}/({B})")
    return mp.mpf(int(c.numerator())) / int(c.denominator())


def sigma_chi(N, p, k):
    chi = [0] + [int(pari(f"kronecker({a},{p})")) for a in range(1, p)]
    sg = [0] * (N + 1)
    for d in range(1, N + 1):
        if d % p == 0:
            continue
        w = chi[d % p] * mp.mpf(d) ** (k - 1)
        for n in range(d, N + 1, d):
            sg[n] += w
    return sg


def Etilde(tau, c, sg):
    q = mp.e ** (2j * mp.pi * tau)
    tot, qn = mp.mpf(1), mp.mpf(1)
    for n in range(1, len(sg)):
        qn *= q
        tot += c * sg[n] * qn
    return tot


def main():
    tests = ok = bad = ctl = ctln = 0
    mp.mp.dps = 60
    for p in (13, 17, 29):
        k = (p - 1) // 2
        c = eis_c(p)
        sg = sigma_chi(600, p, k)

        def chi(d):
            return int(pari(f"kronecker({d},{p})"))

        for a_, d_ in ((1, 1), (2, (1 + p) // 2), (3, (1 + 2 * p) // 3 if (1 + 2 * p) % 3 == 0 else (1 + p) // 3)):
            b_ = (a_ * d_ - 1) // p
            if a_ * d_ - b_ * p != 1:
                continue
            tau0 = mp.mpc(-d_, 0.9) / p  # |cτ0 + d| = 0.9
            tau1 = (a_ * tau0 + b_) / (p * tau0 + d_)
            lhs = Etilde(tau1, c, sg)
            e0 = Etilde(tau0, c, sg)
            tests += 1
            ok += abs(lhs / (chi(d_) * (p * tau0 + d_) ** k * e0) - 1) < mp.mpf(10) ** -15
            bad += abs(lhs / (-chi(d_) * (p * tau0 + d_) ** k * e0) - 1) < mp.mpf(10) ** -15
        # control: γ = [[1,0],[1,1]] is not in Γ_0(p); take τ0 = -1 + 0.9 i  (cτ0 + d = 0.9 i)
        tau0 = mp.mpc(-1, 0.9)
        tau1 = tau0 / (tau0 + 1)
        ctln += 1
        ctl += abs(Etilde(tau1, c, sg) / ((tau0 + 1) ** k * Etilde(tau0, c, sg)) - 1) < mp.mpf(10) ** -15
    print(
        f"(M) Ẽ(γτ) = χ(d)(cτ+d)^k Ẽ(τ): {ok} of {tests} matrices; control −χ: {bad}; "
        f"control γ outside Γ_0(p): {ctl} of {ctln}"
    )


if __name__ == "__main__":
    main()


def Xvals(plist):

    out = {}
    for p, b, pi_ in cases(100, True):
        if p not in plist:
            continue
        mp.mp.dps = 90
        tau = mp.mpc(b, 1) / (2 * p * p)
        k = (p - 1) // 2
        m = (p - 1) // 4
        c = eis_c(p)
        N = int(95 * 2.31 / (2 * mp.pi / (2 * p * p))) + 10
        sg = sigma_chi(N, p, k)
        E = Etilde(tau, c, sg)
        # θ(τ_p) = Σ (k/p) q^{k²}
        K = int(math.sqrt(95 * 2.31 * 2 * p * p / (2 * math.pi))) + 3
        q = mp.e ** (2j * mp.pi * tau)
        th = sum(int(pari(f"kronecker({n},{p})")) * q ** (n * n) for n in range(-K, K + 1) if n % p)
        Dv = D_vals(tau, 0.5, m, K)
        dT = dpow(Dv, mp.mpf(1) / 2, m, tau)
        out[p] = (th * E / dT, th, E, dT, pi_, b)
        print(p, "X =", mp.nstr(th * E / dT, 25), flush=True)
    return out


if __name__ == "__main__" and len(sys.argv) > 1:
    Xvals([int(a) for a in sys.argv[1:]])
