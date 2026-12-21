"""Law 235: the congruences of (53) and (58) at a conductor of several primes, in one form.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, E = A(d) with lattice Λ = Ω O_K and Grössencharakter ψ. Let N = ℓ n be a product
of distinct primes split in K, 𝔑 = 𝔩 𝔫 as in (226) and (233), k = (ℓ + 1)/2, and ψ(𝔫) = ∏ ψ(𝔮) over the primes of 𝔫.
With e_k(𝔫) = Σ′ (β/𝔫) (Ωβ)^(−k), S_k(𝔫) = Σ′ (β/√−d)(β/𝔫) (Ωβ)^(−k), U(N) of (226) and W(N) of (233),

    (235) U(N)² ≡ (√−d/𝔑) ψ(𝔫) e_k(𝔫)² / √−d    (N ≡ 3 mod 4),
          W(N)² ≡ −(√−d/𝔑) ψ(𝔫) S_k(𝔫)²          (N ≡ 1 mod 4)      (mod 𝔩).

At n = 1 the lines are (53) and (58). At N ≡ 3 mod 4 the first line is (228), (230) and (231), by (232) and
π*_𝔫 = (√−d/𝔫) ψ(𝔫), so this script checks the second line, at two primes. With P = Ω/√−d and Q = Ω/π_𝔮, it sums
(u/d)(v/q) ℘^(k−2)(uP + vQ) mod ℓ, on the line of E[𝔮] where Frobenius acts as ψ(𝔩) mod 𝔮, which gives
(√−d ψ(𝔮))^(2k) S_k(𝔮)². It skips the cases where ψ(𝔩) ≡ ±ψ(𝔩̄) mod 𝔮, as the line is not cut out there.

The rule was fit below N = 12,000 with ℓ ≤ 400. Controls: +(√−d/𝔑) for −(√−d/𝔑); ψ(𝔮̄) for ψ(𝔮).

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_congruence_dn.py [--max 40000] [--lmax 1000]
       [--qmax 300] [--dqmax 3000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import heegner5
from heegner import CURVES
from hopkins_composite import pderiv
from hopkins_congruence3 import point
from hopkins_dn import FIELDS, conj, leg, psi, split_primes

FIT, FITL = 12000, 400


def esum_dq(pari, d, ell, ul, vl, q, rq, hd):
    """4 T² / (k − 1)!² mod ℓ, T = Σ_{u ≤ (d−1)/2, v} (u/d)(v/q) ℘^(k−2)(uP + vQ), P ∈ E[√−d], Q ∈ E[𝔮]"""
    _, c4, c6 = CURVES[d]
    g2, g3 = c4 * pow(12, -1, ell) % ell, c6 * pow(216, -1, ell) % ell
    a4, a6 = -g2 * pow(4, -1, ell) % ell, -g3 * pow(4, -1, ell) % ell
    E = pari.ellinit([0, 0, 0, a4, a6], ell)
    al, alb = (ul + vl * rq) % q, (ul + vl * (1 - rq)) % q
    if al in (alb, (-alb) % q):
        return None
    psi = pari.elldivpol(E, q)
    nx = pari.ellxn(E, min(al, q - al))
    G = pari.gcd(psi, pari.lift(pari.Mod(pari("'x"), psi) ** ell * nx[1] - nx[0]))
    assert int(pari.poldegree(G)) == (q - 1) // 2
    H = pari.Pol([pari.Mod(c, ell) for c in reversed(hd)], "x")
    Y = pari("'Y")
    x1, y1, _ = point(pari, pari.ffgen(pari.factor(H)[0][0], "a"), a4, a6, Y)
    h = pari.factor(pari.Pol([x1 ** 0 * c for c in pari.Vec(G)], "x"))[0][0]
    if int(pari.poldegree(h)) == 1:
        x2 = -pari.polcoef(h, 0) / pari.polcoef(h, 1)
    else:
        x2, m = pari.ffextend(x1, h, "c")
        x1, y1 = pari.ffmap(m, x1), pari.ffmap(m, y1)
    x2, y2, m = point(pari, x2, a4, a6, Y)
    if m is not None:
        x1, y1 = pari.ffmap(m, x1), pari.ffmap(m, y1)
    EF = pari.ellinit([0, 0, 0, a4, a6], x2)
    M1, M2 = [None, [x1, y1]], [None, [x2, y2]]
    for _ in range(2, d):
        M1.append(pari.elladd(EF, M1[-1], M1[1]))
    assert pari.ellmul(EF, M1[1], d) == [0]
    for _ in range(2, q):
        M2.append(pari.elladd(EF, M2[-1], M2[1]))
    k = (ell + 1) // 2
    if k % 2 == 0:
        A = pari.Pol([pari.Mod(c, ell) for c in reversed(pderiv(ell, g2, g3, (k - 2) // 2))], "x")
    else:
        B = pderiv(ell, g2, g3, (k - 3) // 2)
        A = pari.Pol([pari.Mod(i * c, ell) for i, c in reversed(list(enumerate(B)))][:-1], "x")
    T = 0
    for a1 in range(1, (d - 1) // 2 + 1):
        for a2 in range(1, q):
            Q = pari.elladd(EF, M1[a1], M2[a2])
            val = pari.subst(A, "x", Q[0])
            T += leg(a1, d) * leg(a2, q) * (val * 2 * Q[1] if k % 2 else val)
    T2 = pari("e -> e.pol")(4 * T * T)
    assert T2 == 0 or int(pari.poldegree(T2)) == 0
    return int(pari.lift(pari.polcoef(T2, 0))) * pow(math.factorial(k - 1) % ell, -2, ell) % ell if T2 != 0 else 0


def job(args):
    d, p, rp, gp, q, rq, gq, lmax, qmax, dqmax, h = args
    try:
        import cypari2
        from heegner3 import eta2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10**9, silent=True)
        N = p * q
        n = d * N
        mods = [pari.Mod((2 * rp - 1) % p, p), pari.Mod((2 * rq - 1) % q, q), pari.Mod(0, d)]
        b = next(x for x in (int(pari.lift(pari.chinese(mods + [pari.Mod(e, 4)]))) for e in (1, 3))
                 if (x * x + d) % (4 * n) == 0)
        tau = (-b + 1j * math.sqrt(d)) / (2 * n)
        Wf = abs(sum(theta(f, tau, n) for f in forms(-n))) / (n ** 0.25 * eta2(d))
        W = round(Wf)
        o = Counter(pairs=1)
        o["W an integer"] += abs(Wf - W) < 1e-6
        for ell, rl, gl, oq, ro, go in ((p, rp, gp, q, rq, gq), (q, rq, gq, p, rp, gp)):
            if ell <= 3 or ell > lmax or oq > qmax or d * oq > dqmax:
                continue
            par = str(ell % 4)
            e2 = esum_dq(pari, d, ell, *psi(d, gl), oq, ro, [heegner5.md(c, ell) for c in h])
            if e2 is None:
                o[f"{par} skipped"] += 1
                continue
            o[f"{par} n"] += 1
            X = W * W % ell
            o[f"{par} zeros"] += X == 0
            o[f"{par} zero rule"] += (X == 0) == (e2 == 0)
            if X == 0:
                continue
            s = (2 * rl - 1) % ell
            sym = leg(s, ell) * leg(2 * ro - 1, oq)
            Q, Qb = psi(d, go), conj(psi(d, go))
            base = e2 * pow(s * s, -1, ell) % ell                       # ψ(𝔮)² S_k(𝔮)² mod 𝔩, as (−d)^(k−1) ≡ 1
            ok = X == -sym * base * pow(Q[0] + Q[1] * rl, -1, ell) % ell
            o[f"{par} (235)"] += ok
            if N >= FIT or ell > FITL:
                o["held out n"] += 1
                o["held out"] += ok
            o[f"{par} control sign"] += X == sym * base * pow(Q[0] + Q[1] * rl, -1, ell) % ell
            o[f"{par} control conjugate"] += X == -sym * base * pow(Qb[0] + Qb[1] * rl, -1, ell) % ell
        return d, o
    except Exception as ex:
        raise RuntimeError(f"{d} {p} {q} {ex!r}") from None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max", type=int, default=40000)
    parser.add_argument("--lmax", type=int, default=1000)
    parser.add_argument("--qmax", type=int, default=300)
    parser.add_argument("--dqmax", type=int, default=3000)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    import cypari2
    pari = cypari2.Pari()
    tasks = []
    for d in FIELDS:
        h = heegner5.torsion(d)[0]
        P = split_primes(pari, d, args.max // 3 + 1)
        for p in P:
            for q in P:
                if p < q and (p * q) % 4 == 1 and p * q < args.max and min(p, q) <= args.qmax:
                    tasks.append((d, p, *P[p], q, *P[q], args.lmax, args.qmax, args.dqmax, h))
    tot = {}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, o in pool.imap_unordered(job, tasks, chunksize=1):
            tot.setdefault(d, Counter()).update(o)
    print(f"# N = ℓq ≡ 1 mod 4 below {args.max:,}, ℓ ≤ {args.lmax:,}, q ≤ {args.qmax}, dq ≤ {args.dqmax:,}; "
          "the second line of (235)")
    for d in sorted(tot):
        o = tot[d]
        held = ""
        if o["held out n"]:
            held = f"; held out (N ≥ {FIT:,} or ℓ > {FITL}) at {o['held out']} of {o['held out n']}"
        print(f"d = {d}: {o['pairs']} pairs, W an integer at {o['W an integer']}{held}")
        for par in ("1", "3"):
            if o[f"{par} n"] or o[f"{par} skipped"]:
                print(f"  ℓ ≡ {par} mod 4: {o[f'{par} n']} congruences, {o[f'{par} skipped']} skipped, "
                      f"{o[f'{par} zeros']} with ℓ | W, zero rule at {o[f'{par} zero rule']}; (235) at "
                      f"{o[f'{par} (235)']} of {o[f'{par} n'] - o[f'{par} zeros']}; with +(√−d/𝔑) (control) at "
                      f"{o[f'{par} control sign']}, with ψ(𝔮̄) (control) at {o[f'{par} control conjugate']}")


if __name__ == "__main__":
    main()
