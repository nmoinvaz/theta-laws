"""Law 239: the congruences of (235) at the conductors of (237).

In the setting of (237), K = Q(√−7), z = (1 + √−7)/2, E = A(7) with lattice Λ = Ω O_K, and W(N) the integer of (237)
at φ = χ₂ (·/√−7)^e (·/𝔑) β of conductor 𝔭₂^k (√−7)^e 𝔑. Let N = ℓ n with ℓ prime, 𝔑 = 𝔩 𝔫′, 𝔫 = 𝔭₂^k 𝔫′,
ψ(𝔫) = z^k ∏ ψ(𝔮) over the primes of 𝔫′ as in (232), and (√−7/𝔑)₂ = χ₂(√−7) (√−7/𝔑), with χ₂(a + bz) = χ₂(a + b r₂).
With κ = (ℓ + 1)/2, e_κ(𝔫) = Σ′ χ₂(β) (β/𝔫′) (Ωβ)^(−κ) and S_κ(𝔫) = Σ′ χ₂(β) (β/√−7) (β/𝔫′) (Ωβ)^(−κ),

    (239) W(N)² ≡ (√−7/𝔑)₂ ψ(𝔫) e_κ(𝔫)² / √−7     (e = 0),
          W(N)² ≡ −(√−7/𝔑)₂ ψ(𝔫) S_κ(𝔫)²          (e = 1)      (mod 𝔩).

These are the two lines of (235), with χ₂ for the symbol at 𝔭₂^k and ψ(𝔭₂) = z. Mod ℓ the sum is
T = Σ χ₂(w) (u/7)^e ∏ (v_j/q_j) ℘^(κ−2)(wR + uP + Σ v_j Q_j), R = Ω/z^k, P ∈ E[√−7] and Q_j ∈ E[𝔮_j], with
℘(R) found over K from the lattice and reduced mod 𝔩; T²/(κ − 1)!² ≡ g² S² for g = z^k (√−7)^e ψ(𝔫′), as 2κ = ℓ + 1.
Cases where Frobenius does not separate a pair of lines are skipped, and so are those of degree above --degmax and
those with N/ℓ above --nmax.

The constant was fit at one prime below 3,000. Two and three primes are held out. Controls: the opposite sign; ψ(𝔫̄)
for ψ(𝔫); (√−7/𝔑) for (√−7/𝔑)₂, which differ only where χ₂(√−7) = −1, at χ_−4 and χ_8.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_congruence_at_2.py [--max1 6000]
       [--max2 20000] [--qmax 150] [--max3 60000] [--nmax3 600] [--nmax 600] [--degmax 400] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter
from fractions import Fraction

import heegner5
from heegner import CURVES
from hopkins_at_2 import CHARS, D, FAMILIES, root2
from hopkins_composite import pderiv
from hopkins_congruence3 import point
from hopkins_congruence_dn import ordpm
from hopkins_dn import conj, leg, mul, products, psi, split_primes

FIT = 3000


def tors2(k):
    """℘(w Ω/z^k) over w in (Z/2^k)^×/±1 as a monic polynomial over K, coefficients (a, b) for a + b√−7"""
    import cypari2
    pari = cypari2.Pari()
    pari.set_real_precision(200)
    E = pari(f"ellinit({CURVES[D][0]})")
    w1, w2 = E.omega()[0], E.omega()[1]
    z = (1 + pari("sqrt(-7)")) / 2
    t = w2 / w1
    b = pari.round(pari.imag(t) / pari.imag(z))
    assert abs(b) == 1 and abs(t - b * z - pari.round(pari.real(t - b * z))) < pari("1e-100")    # Λ = ω₁ O_K
    X = pari("'X")
    h = pari(1)
    for w in range(1, 2 ** (k - 1), 2):
        h *= X - pari.ellwp(E, w * w1 / z ** k)
    big = pari(10) ** 60
    def rat(x):
        return Fraction(str(pari.bestappr(x, big)))
    cs = [h.polcoef(i) for i in range(int(pari.poldegree(h)) + 1)]
    out = [(rat(pari.real(c)), rat(pari.imag(c) / pari.sqrt(D))) for c in cs]
    sq = pari(f"sqrt(-{D})")
    assert all(abs(h.polcoef(i) - pari(str(a)) - pari(str(c)) * sq) < pari("1e-150") for i, (a, c) in enumerate(out))
    return out


def esum(pari, ell, rl, ul, vl, k, chi2, h2, e, hd, others, degmax):
    """T²/(κ − 1)!² mod ℓ; None where a pair of lines is not separated, "deg" above degmax"""
    _, c4, c6 = CURVES[D]
    g2, g3 = c4 * pow(12, -1, ell) % ell, c6 * pow(216, -1, ell) % ell
    a4, a6 = -g2 * pow(4, -1, ell) % ell, -g3 * pow(4, -1, ell) % ell
    E = pari.ellinit([0, 0, 0, a4, a6], ell)
    deg = 2
    for q, rq in others:
        deg = math.lcm(deg, ordpm(ul + vl * rq, q))
    if e:
        deg = math.lcm(deg, ordpm(ul + vl * pow(2, -1, D), D))
    if deg > degmax:
        return "deg"
    polys = []
    if e:
        polys.append((pari.Pol([pari.Mod(heegner5.md(c, ell), ell) for c in reversed(hd)], "x"), D))
    for q, rq in others:
        al, alb = (ul + vl * rq) % q, (ul + vl * (1 - rq)) % q
        if al in (alb, (-alb) % q):
            return None
        psi_q = pari.elldivpol(E, q)
        nx = pari.ellxn(E, min(al, q - al))
        G = pari.gcd(psi_q, pari.lift(pari.Mod(pari("'x"), psi_q) ** ell * nx[1] - nx[0]))
        assert int(pari.poldegree(G)) == (q - 1) // 2
        polys.append((G, q))
    s = (2 * rl - 1) % ell
    H2 = pari.Pol([pari.Mod((heegner5.md(a, ell) + heegner5.md(b, ell) * s) % ell, ell) for a, b in reversed(h2)], "x")
    Y = pari("'Y")
    x1, y1, _ = point(pari, pari.ffgen(pari.factor(H2)[0][0], "a"), a4, a6, Y)
    pts = [[x1, y1]]
    lines = [(2 ** k, lambda w: chi2(w % 8))]
    for G, q in polys:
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
        lines.append((q, lambda v, q=q: leg(v, q)))
    EF = pari.ellinit([0, 0, 0, a4, a6], pts[-1][0])
    mult = []
    for pt, (o, _) in zip(pts, lines):
        M = [[0], pt]
        for _ in range(2, o):
            M.append(pari.elladd(EF, M[-1], pt))
        assert pari.ellmul(EF, pt, o) == [0] and pari.ellmul(EF, pt, o // 2 if o % 2 == 0 else 1) != [0]
        mult.append(M)
    kap = (ell + 1) // 2
    if kap % 2 == 0:
        A = pari.Pol([pari.Mod(c, ell) for c in reversed(pderiv(ell, g2, g3, (kap - 2) // 2))], "x")
    else:
        B = pderiv(ell, g2, g3, (kap - 3) // 2)
        A = pari.Pol([pari.Mod(i * c, ell) for i, c in reversed(list(enumerate(B)))][:-1], "x")
    sums = [(1, [0])]
    for M, (o, wt) in zip(mult, lines):
        sums = [(w * wt(v), pari.elladd(EF, R, M[v])) for w, R in sums for v in range(1, o) if wt(v)]
    T = 0
    for w, Q in sums:
        v = pari.subst(A, "x", Q[0])
        T += w * (v * 2 * Q[1] if kap % 2 else v)
    T2 = pari("e -> e.pol")(T * T)
    assert T2 == 0 or int(pari.poldegree(T2)) == 0
    t2 = int(pari.lift(pari.polcoef(T2, 0))) if T2 != 0 else 0
    return t2 * pow(math.factorial(kap - 1) % ell, -2, ell) % ell


def job(args):
    name, e, ps, rs, gs, h2, hd, degmax, nmax = args
    try:
        import cypari2
        from heegner3 import eta2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10**9, silent=True)
        k, chi2 = CHARS[name]
        N = math.prod(ps)
        n = 2 ** k * N * D ** e
        s2 = 2 * root2(k + 1) - 1
        mods = [pari.Mod(s2, 2 ** (k + 1))] + [pari.Mod(2 * r - 1, p) for p, r in zip(ps, rs)]
        b = int(pari.lift(pari.chinese(mods + ([pari.Mod(0, D)] if e else []))))
        assert (b * b + D) % (4 * n) == 0
        tau = (-b + 1j * math.sqrt(D)) / (2 * n)
        Wf = abs(sum(theta(f, tau, n) for f in forms(-n))) / (n ** 0.25 * eta2(D))
        W = round(Wf)
        assert abs(Wf - W) < 1e-6
        c2 = chi2(s2 % 8)
        sym = c2 * math.prod(leg(2 * r - 1, p) for p, r in zip(ps, rs))
        o = Counter(cases=1)
        for i, ell in enumerate(ps):
            if ell <= 3 or N // ell > nmax:
                continue
            rl = rs[i]
            js = [j for j in range(len(ps)) if j != i]
            t2 = esum(pari, ell, rl, *psi(D, gs[i]), k, chi2, h2, e, hd, [(ps[j], rs[j]) for j in js], degmax)
            if t2 is None or t2 == "deg":
                o["skipped" if t2 is None else "over the degree"] += 1
                continue
            o["n"] += 1
            X = W * W % ell
            o["zero rule"] += (X == 0) == (t2 == 0)
            if X == 0:
                o["zeros"] += 1
                continue
            gn = (1, 0)
            for j in js:
                gn = mul(gn, psi(D, gs[j]), 2)
            pn = pow(rl, k, ell) * (gn[0] + gn[1] * rl) % ell                       # ψ(𝔫) mod 𝔩
            pnb = pow(1 - rl, k, ell) * (conj(gn)[0] + conj(gn)[1] * rl) % ell
            g2 = pow(rl, 2 * k, ell) * pow(-D, e, ell) * pow(gn[0] + gn[1] * rl, 2, ell) % ell
            S2 = t2 * pow(g2, -1, ell) % ell                                          # e_κ(𝔫)² or S_κ(𝔫)² mod 𝔩
            f = (-1) ** e * pow(2 * rl - 1, e - 1, ell) * S2 % ell
            ok = X == sym * pn * f % ell
            o["(239)"] += ok
            if len(ps) > 1 or ell > FIT:
                o["held out n"] += 1
                o["held out"] += ok
            o["the opposite sign"] += X == -sym * pn * f % ell
            o["ψ(𝔫̄) for ψ(𝔫)"] += X == sym * pnb * f % ell
            o["(√−7/𝔑) for (√−7/𝔑)₂"] += X == c2 * sym * pn * f % ell
        return (name, e, len(ps)), o
    except Exception as ex:
        raise RuntimeError(f"{name} {e} {ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max1", type=int, default=6000)
    ap.add_argument("--max2", type=int, default=20000)
    ap.add_argument("--qmax", type=int, default=150)
    ap.add_argument("--max3", type=int, default=60000)
    ap.add_argument("--nmax3", type=int, default=600)
    ap.add_argument("--nmax", type=int, default=600)
    ap.add_argument("--degmax", type=int, default=400)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    import cypari2
    pari = cypari2.Pari()
    H2 = {k: tors2(k) for k in (2, 3)}
    hd, _ = heegner5.torsion(D)
    P = split_primes(pari, D, max(a.max1, a.max2, a.max3))
    primes = [p for p in sorted(P) if p != 2]
    tasks = []
    for name, e, nmod in FAMILIES:
        h2 = H2[CHARS[name][0]]

        def add(ps):
            tasks.append((name, e, ps, [P[x][0] for x in ps], [P[x][1] for x in ps], h2, hd, a.degmax, a.nmax))
        for p in primes:
            if p % 4 == nmod and p < a.max1:
                add((p,))
        for ps in products(primes, 2, a.max2):
            if math.prod(ps) % 4 == nmod and ps[0] <= a.qmax:
                add(ps)
        for ps in products(primes, 3, a.max3):
            if math.prod(ps) % 4 == nmod and ps[0] * ps[1] <= a.nmax3:
                add(ps)
    tasks.sort(key=lambda t: -math.prod(t[2]))
    with multiprocessing.Pool(a.jobs) as pool:
        res = pool.map(job, tasks, chunksize=1)
    tot = {}
    for key, o in res:
        tot.setdefault(key, Counter()).update(o)
    print(f"# d = 7, N with one prime below {a.max1:,}, two below {a.max2:,} with the smaller ≤ {a.qmax}, three below "
          f"{a.max3:,} with the two smaller below {a.nmax3}; every prime ℓ > 3 of N with N/ℓ ≤ {a.nmax} as the "
          "congruence prime")
    for name, e, nmod in FAMILIES:
        for w in (1, 2, 3):
            o = tot.get((name, e, w))
            if not o:
                continue
            fam = name + (" (β/√−7)" if e else "")
            nz = o["n"] - o["zeros"]
            ctl = ("the opposite sign", "ψ(𝔫̄) for ψ(𝔫)", "(√−7/𝔑) for (√−7/𝔑)₂")
            print(f"{fam}, N ≡ {nmod} mod 4, {w} prime{'s' if w > 1 else ''}: {o['cases']} cases, "
                  f"{o['n']} congruences ({o['skipped']} skipped, {o['over the degree']} over the degree); "
                  f"W ≡ 0 exactly where the sum is at {o['zero rule']} of {o['n']}; (239) at {o['(239)']} of {nz}, "
                  f"{o['held out']} of {o['held out n']} held out; controls: "
                  + "; ".join(f"{t} at {o[t]}" for t in ctl))


if __name__ == "__main__":
    main()
