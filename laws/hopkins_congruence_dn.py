"""Law 235: the congruences of (53) and (58) at a conductor of several primes, in one form.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, E = A(d) with lattice Λ = Ω O_K and Grössencharakter ψ. Let N = ℓ n be a product
of distinct primes split in K, 𝔑 = 𝔩 𝔫 as in (226) and (233), k = (ℓ + 1)/2, and ψ(𝔫) = ∏ ψ(𝔮) over the primes of 𝔫.
With e_k(𝔫) = Σ′ (β/𝔫) (Ωβ)^(−k), S_k(𝔫) = Σ′ (β/√−d)(β/𝔫) (Ωβ)^(−k), U(N) of (226) and W(N) of (233),

    (235) U(N)² ≡ (√−d/𝔑) ψ(𝔫) e_k(𝔫)² / √−d    (N ≡ 3 mod 4),
          W(N)² ≡ −(√−d/𝔑) ψ(𝔫) S_k(𝔫)²          (N ≡ 1 mod 4)      (mod 𝔩).

At n = 1 the lines are (53) and (58). At N ≡ 3 mod 4 the first line is (228), (230) and (231), by (232) and
π*_𝔫 = (√−d/𝔫) ψ(𝔫), so this script checks the second line, at two and three primes. With P = Ω/√−d and
Q = Ω/π_𝔮, it sums (u/d)(v/q) ℘^(k−2)(uP + vQ) mod ℓ, on the line of E[𝔮] where Frobenius acts as ψ(𝔩) mod 𝔮, which
gives (√−d ψ(𝔮))^(2k) S_k(𝔮)². It skips the cases where ψ(𝔩) ≡ ±ψ(𝔩̄) mod 𝔮, as the line is not cut out there,
and those whose points need degree above --degmax over F_ℓ.

At three primes P is added to points of two lines. The rule was fit at two primes below N = 12,000 with ℓ ≤ 400.
Controls: +(√−d/𝔑) for −(√−d/𝔑); ψ(𝔫̄) for ψ(𝔫).

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_congruence_dn.py [--max 40000]
       [--max3 300000] [--lmax 1000] [--qmax 300] [--nmax3 1500] [--dqmax 3000] [--dqmax3 12000] [--degmax 700]
       [--jobs 8] [--fields 7,11,19,43,67,163]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import heegner5
from heegner import CURVES
from hopkins_composite import pderiv
from hopkins_congruence3 import point
from hopkins_dn import FIELDS, conj, leg, products, psi, split_primes

FIT, FITL = 12000, 400


def ordpm(a, q):
    """the order of a in (Z/q)^×/±1"""
    a %= q
    x, k = a, 1
    while x not in (1, q - 1):
        x = x * a % q
        k += 1
    return k


def degree(d, ul, vl, others):
    """the degree over F_ℓ of the x-coordinates of uP + Σ v_j Q_j: Frobenius acts on E[√−d] and E[𝔮_j] by ψ(𝔩)"""
    k = ordpm(ul + vl * pow(2, -1, d), d)
    for q, r in others:
        k = math.lcm(k, ordpm(ul + vl * r, q))
    return k


def esum(pari, d, ell, ul, vl, others, hd):
    """4 T² / (k − 1)!² mod ℓ, T = Σ (u/d) ∏ (v_j/q_j) ℘^(k−2)(uP + Σ v_j Q_j) over u ≤ (d−1)/2 and all v_j,
    P ∈ E[√−d] and Q_j ∈ E[𝔮_j] for others = [(q_j, r_j)]; None where a line is not cut out"""
    _, c4, c6 = CURVES[d]
    g2, g3 = c4 * pow(12, -1, ell) % ell, c6 * pow(216, -1, ell) % ell
    a4, a6 = -g2 * pow(4, -1, ell) % ell, -g3 * pow(4, -1, ell) % ell
    E = pari.ellinit([0, 0, 0, a4, a6], ell)
    Gs = []
    for q, rq in others:
        al, alb = (ul + vl * rq) % q, (ul + vl * (1 - rq)) % q
        if al in (alb, (-alb) % q):
            return None
        psi_q = pari.elldivpol(E, q)
        nx = pari.ellxn(E, min(al, q - al))
        G = pari.gcd(psi_q, pari.lift(pari.Mod(pari("'x"), psi_q) ** ell * nx[1] - nx[0]))
        assert int(pari.poldegree(G)) == (q - 1) // 2
        Gs.append(G)
    H = pari.Pol([pari.Mod(c, ell) for c in reversed(hd)], "x")
    Y = pari("'Y")
    x1, y1, _ = point(pari, pari.ffgen(pari.factor(H)[0][0], "a"), a4, a6, Y)
    pts = [[x1, y1]]
    for G in Gs:
        top = pts[0][0]
        h = pari.factor(pari.Pol([top ** 0 * c for c in pari.Vec(G)], "x"))[0][0]
        if int(pari.poldegree(h)) == 1:
            xn = -pari.polcoef(h, 0) / pari.polcoef(h, 1)
        else:
            xn, m = pari.ffextend(top, h, "c")
            pts = [[pari.ffmap(m, a), pari.ffmap(m, b)] for a, b in pts]
        xn, yn, m = point(pari, xn, a4, a6, Y)
        if m is not None:
            pts = [[pari.ffmap(m, a), pari.ffmap(m, b)] for a, b in pts]
        pts.append([xn, yn])
    EF = pari.ellinit([0, 0, 0, a4, a6], pts[-1][0])
    orders = [d] + [q for q, _ in others]
    mult = []
    for pt, o in zip(pts, orders):
        M = [[0], pt]
        for _ in range(2, o):
            M.append(pari.elladd(EF, M[-1], pt))
        assert pari.ellmul(EF, pt, o) == [0]
        mult.append(M)
    k = (ell + 1) // 2
    if k % 2 == 0:
        A = pari.Pol([pari.Mod(c, ell) for c in reversed(pderiv(ell, g2, g3, (k - 2) // 2))], "x")
    else:
        B = pderiv(ell, g2, g3, (k - 3) // 2)
        A = pari.Pol([pari.Mod(i * c, ell) for i, c in reversed(list(enumerate(B)))][:-1], "x")
    sums = [(1, [0])]                                                    # (∏ (v_j/q_j), Σ v_j Q_j)
    for M, o in zip(mult[1:], orders[1:]):
        sums = [(w * leg(v, o), pari.elladd(EF, R, M[v])) for w, R in sums for v in range(1, o)]
    T = 0
    for u in range(1, (d - 1) // 2 + 1):
        for w, R in sums:
            Q = pari.elladd(EF, mult[0][u], R)
            val = pari.subst(A, "x", Q[0])
            T += leg(u, d) * w * (val * 2 * Q[1] if k % 2 else val)
    T2 = pari("e -> e.pol")(4 * T * T)
    assert T2 == 0 or int(pari.poldegree(T2)) == 0
    return int(pari.lift(pari.polcoef(T2, 0))) * pow(math.factorial(k - 1) % ell, -2, ell) % ell if T2 != 0 else 0


def job(args):
    d, ps, rs, gs, lmax, nmax, dqmax, degmax, h = args
    try:
        import cypari2
        from heegner3 import eta2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10**9, silent=True)
        N = math.prod(ps)
        n = d * N
        mods = [pari.Mod((2 * r - 1) % p, p) for p, r in zip(ps, rs)] + [pari.Mod(0, d)]
        b = next(x for x in (int(pari.lift(pari.chinese(mods + [pari.Mod(e, 4)]))) for e in (1, 3))
                 if (x * x + d) % (4 * n) == 0)
        tau = (-b + 1j * math.sqrt(d)) / (2 * n)
        Wf = abs(sum(theta(f, tau, n) for f in forms(-n))) / (n ** 0.25 * eta2(d))
        W = round(Wf)
        o = Counter(cases=1)
        o["W an integer"] += abs(Wf - W) < 1e-6
        sym = math.prod(leg(2 * r - 1, p) for p, r in zip(ps, rs))         # (√−d/𝔑)
        for i, ell in enumerate(ps):
            js = [j for j in range(len(ps)) if j != i]
            if ell <= 3 or ell > lmax or N // ell > nmax or n // ell > dqmax:
                continue
            rl = rs[i]
            par = str(ell % 4)
            others = [(ps[j], rs[j]) for j in js]
            if degree(d, *psi(d, gs[i]), others) > degmax:
                o[f"{par} over the degree"] += 1
                continue
            e2 = esum(pari, d, ell, *psi(d, gs[i]), others, [heegner5.md(c, ell) for c in h])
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
            pn = math.prod(psi(d, gs[j])[0] + psi(d, gs[j])[1] * rl for j in js) % ell          # ψ(𝔫) mod 𝔩
            pnb = math.prod(conj(psi(d, gs[j]))[0] + conj(psi(d, gs[j]))[1] * rl for j in js) % ell
            base = e2 * pow(s * s, -1, ell) % ell                       # ψ(𝔫)² S_k(𝔫)² mod 𝔩, as (−d)^(k−1) ≡ 1
            ok = X == -sym * base * pow(pn, -1, ell) % ell
            o[f"{par} (235)"] += ok
            if len(ps) > 2 or N >= FIT or ell > FITL:
                o["held out n"] += 1
                o["held out"] += ok
            o[f"{par} control sign"] += X == sym * base * pow(pn, -1, ell) % ell
            o[f"{par} control conjugate"] += X == -sym * base * pow(pnb, -1, ell) % ell
        return (d, len(ps)), o
    except Exception as ex:
        raise RuntimeError(f"{d} {ps} {ex!r}") from None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max", type=int, default=40000)
    parser.add_argument("--max3", type=int, default=300000)
    parser.add_argument("--lmax", type=int, default=1000)
    parser.add_argument("--qmax", type=int, default=300)
    parser.add_argument("--nmax3", type=int, default=1500)
    parser.add_argument("--dqmax", type=int, default=3000)
    parser.add_argument("--dqmax3", type=int, default=12000)
    parser.add_argument("--degmax", type=int, default=700)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--fields", default=",".join(map(str, FIELDS)))
    args = parser.parse_args()
    import cypari2
    pari = cypari2.Pari()
    tasks = []
    for d in map(int, args.fields.split(",")):
        h = heegner5.torsion(d)[0]
        P = split_primes(pari, d, args.max3 // 15 + 1)
        primes = sorted(P)
        for n, top, nmax, dqmax in ((2, args.max, args.qmax, args.dqmax), (3, args.max3, args.nmax3, args.dqmax3)):
            for ps in products(primes, n, top):
                N = math.prod(ps)
                if N % 4 == 1 and (min(ps) <= nmax if n == 2 else
                                   any(3 < x <= args.lmax and N // x <= nmax and d * N // x <= dqmax for x in ps)):
                    tasks.append((d, ps, [P[x][0] for x in ps], [P[x][1] for x in ps], args.lmax, nmax, dqmax,
                                  args.degmax, h))
    tot = {}
    with multiprocessing.Pool(args.jobs) as pool:
        for key, o in pool.imap_unordered(job, tasks, chunksize=1):
            tot.setdefault(key, Counter()).update(o)
    print(f"# the second line of (235): N = ℓq ≡ 1 mod 4 below {args.max:,} with q ≤ {args.qmax} and dq ≤ "
          f"{args.dqmax:,}, and N = ℓq₁q₂ below {args.max3:,} with q₁q₂ ≤ {args.nmax3:,} and dq₁q₂ ≤ {args.dqmax3:,}; "
          f"ℓ ≤ {args.lmax:,}, the points in degree at most {args.degmax} over F_ℓ")
    for d, n in sorted(tot):
        o = tot[d, n]
        held = ""
        if o["held out n"]:
            why = f"N ≥ {FIT:,} or ℓ > {FITL}" if n == 2 else "all"
            held = f"; held out ({why}) at {o['held out']} of {o['held out n']}"
        print(f"d = {d}, {n} primes: {o['cases']} cases, W an integer at {o['W an integer']}{held}")
        for par in ("1", "3"):
            if o[f"{par} n"] or o[f"{par} skipped"] or o[f"{par} over the degree"]:
                big = f", {o[f'{par} over the degree']} over the degree" if o[f"{par} over the degree"] else ""
                print(f"  ℓ ≡ {par} mod 4: {o[f'{par} n']} congruences, {o[f'{par} skipped']} skipped{big}, "
                      f"{o[f'{par} zeros']} with ℓ | W, zero rule at {o[f'{par} zero rule']}; (235) at "
                      f"{o[f'{par} (235)']} of {o[f'{par} n'] - o[f'{par} zeros']}; with +(√−d/𝔑) (control) at "
                      f"{o[f'{par} control sign']}, with ψ(𝔫̄) (control) at {o[f'{par} control conjugate']}")


if __name__ == "__main__":
    main()
