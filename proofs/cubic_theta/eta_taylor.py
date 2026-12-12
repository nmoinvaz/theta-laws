"""Step 3, RVZ's normalization and the constants of the model.
(a) ∂^k η(ω)/η(ω) = a_k(0) ρ^k, ρ = −Γ(1/3)⁶/(32π⁴), for k ≤ 60, with a_k the exact integers of RVZ's recursion
    (their Theorem 3), and zero for 3 ∤ k. Controls: |ρ| for ρ; the recursion with 16n + 9 for 16n + 3.
(b) ρ (2πi/λ)² = 1/2 for λ = g3(Z[ω])^(1/6) > 0, and E6(E, dX/Y) = −216, E4 = 0 for Y² = 4X³ − 1."""

from base import dpow, eta_dk, mp

mp.mp.dps = 130
w = mp.e ** (2j * mp.pi / 3)


def a_seq(K, c16=3):
    L = 3 * K + 8
    prev = [0] * L
    cur = [0] * L
    cur[0] = 1
    out = [cur[0]]
    for n in range(0, K):
        new = [0] * L
        d = [(i + 1) * cur[i + 1] for i in range(L - 1)] + [0]
        for i in range(L):
            new[i] -= d[i]
            if i + 3 < L:
                new[i + 3] += 8 * d[i]
            if i + 2 < L:
                new[i + 2] -= (16 * n + c16) * cur[i]
            if i + 1 < L:
                new[i + 1] -= 4 * n * (2 * n - 1) * prev[i]
        prev, cur = cur, new
        out.append(cur[0])
    return out


K = 60
A = a_seq(K)
Ac = a_seq(K, 9)
rho = -(mp.gamma(mp.mpf(1) / 3) ** 6) / (32 * mp.pi**4)
vals = [eta_dk(w, k, mmax=140) for k in range(K + 1)]
ok = okz = ctl1 = ctl2 = nn = nz = 0
for k in range(K + 1):
    r = dpow(vals, mp.mpf(1) / 2, k, w) / vals[0]
    if k % 3:
        nz += 1
        okz += abs(r) < mp.mpf(10) ** -60
    else:
        nn += 1
        ok += abs(r / (A[k] * rho**k) - 1) < mp.mpf(10) ** -40
        ctl1 += abs(r / (A[k] * abs(rho) ** k) - 1) < mp.mpf(10) ** -40
        ctl2 += abs(r / (Ac[k] * rho**k) - 1) < mp.mpf(10) ** -40 if Ac[k] else 0
print(
    f"(a) d^k eta(w)/eta(w) = a_k(0) rho^k: {ok} of {nn} (k = 0,3,...,{K}); zero at 3 not| k: {okz} of {nz}; "
    f"controls: |rho| {ctl1}, 16n+9 {ctl2}"
)
qw = mp.e ** (2j * mp.pi * w)


def sig(n, kk):
    return sum(d**kk for d in range(1, n + 1) if n % d == 0)


E6 = 1 - 504 * sum(sig(n, 5) * qw**n for n in range(1, 150))
E4 = 1 + 240 * sum(sig(n, 3) * qw**n for n in range(1, 150))
g3 = (2 * mp.pi) ** 6 * E6 / 216
lam = g3.real ** (mp.mpf(1) / 6)
ra = rho * (2j * mp.pi / lam) ** 2
half = abs(ra - mp.mpf(1) / 2) < mp.mpf(10) ** -60
e6 = ((2j * mp.pi / lam) ** 6 * E6).real
ctl = abs(rho * (2j * mp.pi / (2 * g3) ** (mp.mpf(1) / 6)) ** 2 - mp.mpf(1) / 2) < mp.mpf(10) ** -60
print(
    f"(b) rho_alg = {mp.nstr(ra.real, 25)} (1/2: {half}); E6(E,dX/Y) = {mp.nstr(e6, 20)}; "
    f"|E4(w)| = {mp.nstr(abs(E4), 3)}; control rho_alg with lambda^6 = 2 g3: {ctl}"
)
