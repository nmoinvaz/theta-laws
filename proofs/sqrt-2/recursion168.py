"""Checks of the steps in the proofs of laws (168) and (169), proofs/sqrt-2-congruences.md.

With D = q d/dq, q = e^(2πiτ), θ_i(τ) of nome e^(πiτ), B = θ₄⁴, a = θ₂⁴/θ₄⁴ and x = 2a + 1:

  (a) D log θ₂, D log θ₃, D log θ₄ = (E₂ + θ₂⁴ + 2θ₄⁴, E₂ + θ₂⁴ − θ₄⁴, E₂ − 2θ₂⁴ − θ₄⁴)/24, DE₂ = (E₂² − E₄)/12 and
      E₄ = θ₂⁸ + θ₂⁴θ₄⁴ + θ₄⁸, at two points
  (b) 2E₂(2τ) − E₂(τ) = θ₂(2τ)⁴ + θ₃(2τ)⁴ at two points; at τ₀ = √−2, a = (√2 − 1)/2 and E₂* = (θ₂⁴ + θ₃⁴)/4
  (c) the modified-derivative lemma, symbolically for n ≤ 8, both nonholomorphic and holomorphic (t = 0)
  (d) with g = B x/4: Ω = E₄ + 12(Dg − E₂g/6) + g² = 9B²x²/16, and the step f_[r] = f B^r p_r(a) → p_(r+1), for
      f = θ₄ and f = η³ = θ₂θ₃θ₄/2, symbolically
  (e) p_r(a) = 2^(−9r/2) q_r((2a + 1)/√2) for r ≤ 12, with q_r of (168)
  (f) for (169): D^h η³ ≡ 8^(−h) η³ and θ₃^(4h) H_p(λ) ≡ 1 mod p, as series in q^(1/8), past the Sturm bound,
      p = 5, …, 31; F(λ) ≡ H_p(λ) F(λ)^p mod p for F = ₂F₁(1/2, 1/2; 1; λ), to λ^(3p)

Controls: g = 0 in (d) and (e), which gives a recursion whose values at y = 1 are not m_(1,j); 8^(−h+1) in (f).

usage: uv run --with mpmath --with sympy python proofs/sqrt-2/recursion168.py
"""

import math
import pathlib
import sys

import mpmath as mp
import sympy as sp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "laws"))
from sqrt2_recursion import qpolys  # noqa: E402

mp.mp.dps = 50


def th(i, t):
    return mp.jtheta(i, 0, mp.expjpi(t))


def E(k, t):
    q = mp.expjpi(2 * t)
    c = {2: -24, 4: 240}[k]
    return 1 + c * mp.fsum(mp.mpf(n) ** (k - 1) * q ** n / (1 - q ** n) for n in range(1, 400))


def Dnum(f, t, h=mp.mpf(10) ** -20):
    return (f(t + h) - f(t - h)) / (2 * h) / (2j * mp.pi)


def part_a():
    worst = 0
    for t in (mp.mpc(0.1, 0.8), mp.mpc(-0.3, 1.1)):
        e2, t2, t4 = E(2, t), th(2, t) ** 4, th(4, t) ** 4
        for i, rhs in ((2, e2 + t2 + 2 * t4), (3, e2 + t2 - t4), (4, e2 - 2 * t2 - t4)):
            worst = max(worst, abs(Dnum(lambda s: mp.log(th(i, s)), t) - rhs / 24))
        worst = max(worst, abs(Dnum(lambda s: E(2, s), t) - (e2 ** 2 - E(4, t)) / 12))
        worst = max(worst, abs(E(4, t) - (t2 ** 2 + t2 * t4 + t4 ** 2)))
    return worst


def part_b():
    worst = 0
    for t in (mp.mpc(0.1, 0.8), mp.mpc(-0.3, 1.1)):
        worst = max(worst, abs(2 * E(2, 2 * t) - E(2, t) - th(2, 2 * t) ** 4 - th(3, 2 * t) ** 4))
    z = mp.mpc(0, mp.sqrt(2))
    a0 = th(2, z) ** 4 / th(4, z) ** 4
    e2s = E(2, z) - 3 / (mp.pi * z.imag)
    return worst, abs(a0 - (mp.sqrt(2) - 1) / 2), abs(e2s - (th(2, z) ** 4 + th(3, z) ** 4) / 4)


def part_c():
    k, t, Phi, Om, dOm = sp.symbols("k t Phi Om dOm")
    F = sp.symbols("f0:10")
    ok = 0
    for hol in (False, True):
        tt = 0 if hol else t

        def D(expr):
            out = 0
            for s in expr.free_symbols:
                if s == t:
                    d = t ** 2
                elif s == Phi:
                    d = Phi ** 2 - Om + 2 * tt * Phi
                elif s == Om:
                    d = dOm + 4 * (Phi + tt) * Om
                elif s in F:
                    r = F.index(s)
                    d = F[r + 1] + (k + 2 * r) * (Phi + tt) * F[r] + (r * (k + r - 1) * Om * F[r - 1] if r else 0)
                else:
                    continue
                out += sp.diff(expr, s) * d
            return sp.expand(out)

        g = F[0]
        for n in range(8):
            g = sp.expand(D(g) - (k + 2 * n) * tt * g)
            pred = sum(sp.binomial(n + 1, r) * sp.prod([k + i for i in range(r, n + 1)]) * Phi ** (n + 1 - r) * F[r]
                       for r in range(n + 2))
            ok += sp.expand(g - pred) == 0
    return ok


def part_d(with_g=True):
    """symbolic: returns (Ω identity holds, recursion coefficients for δ = 0, 1)"""
    a, B, E2 = sp.symbols("a B E2")
    t2, t4 = a * B, B
    dlog = {2: (E2 + t2 + 2 * t4) / 24, 3: (E2 + t2 - t4) / 24, 4: (E2 - 2 * t2 - t4) / 24}
    Da = sp.expand(4 * a * (dlog[2] - dlog[4]))
    DB = 4 * B * dlog[4]
    E4 = t2 ** 2 + t2 * t4 + t4 ** 2
    g = B * (2 * a + 1) / 4 if with_g else 0
    Dg = sp.diff(g, a) * Da + sp.diff(g, B) * DB
    Om = sp.expand(E4 + 12 * (Dg - E2 * g / 6) + g ** 2)
    om_ok = sp.simplify(Om - sp.Rational(9, 16) * B ** 2 * (2 * a + 1) ** 2) == 0 if with_g else None
    P, dP = sp.symbols("P dP")
    rows = []
    for d, kap, dlogF in ((0, sp.Rational(1, 2), dlog[4]), (1, sp.Rational(3, 2), dlog[2] + dlog[3] + dlog[4])):
        r = sp.Symbol("r")
        K = kap + 2 * r
        # ϑ_K(f B^r P(a)) / (f B^(r+1)) with D P = dP · Da
        num = (dlogF + r * dlog[4] * 4) * P + dP * Da - K * (E2 - g) / 12 * P
        rows.append(sp.factor(sp.expand(num / B)))
    return om_ok, Om, rows, Da


def arec(top, d, with_g=True):
    """p_r(a) from the a-recursion, exactly"""
    a = sp.Symbol("a")
    kap = sp.Rational(1, 2) + d
    _, Om, _, _ = part_d(with_g)
    B = sp.Symbol("B")
    om = sp.expand(Om / B ** 2 / 144)
    g = (2 * a + 1) / 4 if with_g else 0
    ps = [sp.Integer(0), sp.Integer(1)]
    for r in range(top):
        K = kap + 2 * r
        p = ps[-1]
        lin = K * (g - 2 * a - 1) / 12 + d * (2 * a + 1) / 8
        nxt = sp.expand(a * (a + 1) / 2 * sp.diff(p, a) + lin * p - r * (kap + r - 1) * om * ps[-2])
        ps.append(nxt)
    return ps[1:]


def part_e(with_g=True):
    a, y = sp.symbols("a y")
    ok = 0
    vals = []
    for d in (0, 1):
        qs = qpolys(12, d)
        ps = arec(12, d, with_g)
        for r in range(13):
            q = sum(c * y ** i for i, c in enumerate(qs[r]))
            lhs = sp.expand(ps[r] * 2 ** sp.Rational(9 * r, 2))
            rhs = sp.expand(q.subs(y, (2 * a + 1) / sp.sqrt(2)))
            ok += sp.simplify(lhs - rhs) == 0
            vals.append(sp.nsimplify(lhs.subs(a, (sp.sqrt(2) - 1) / 2)))
    return ok, vals


def series_mod(p, M):
    """θ₂⁴/16, θ₃, θ₄ and η³ as lists in s = q^(1/8), mod p"""
    def theta(sign):
        out = [0] * M
        k = 0
        while 4 * k * k < M:
            out[4 * k * k] = (out[4 * k * k] + (1 if k == 0 else 2) * (sign ** k)) % p
            k += 1
        return out
    eta3 = [0] * M
    n = 0
    while (2 * n + 1) ** 2 < M:
        eta3[(2 * n + 1) ** 2] = ((-1) ** n * (2 * n + 1)) % p
        n += 1
    return theta(1), theta(-1), eta3


def mul(a, b, p, M):
    out = [0] * M
    for i, x in enumerate(a):
        if x:
            for j in range(M - i):
                if b[j]:
                    out[i + j] = (out[i + j] + x * b[j]) % p
    return out


def part_f(shift=0):
    ok = tot = 0
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        h = (p - 1) // 2
        M = 8 * p + 8                                    # p + 1 in q, past the Sturm bound of weight p − 1 on Γ(2)
        t3, t4, eta3 = series_mod(p, M)
        Dh = [(c * pow(i * pow(8, p - 2, p) % p, h, p)) % p for i, c in enumerate(eta3)]
        rhs = [c * pow(8, (-h + shift) % (p - 1), p) % p for c in eta3]
        tot += 1
        ok += Dh == rhs
        t34 = mul(mul(t3, t3, p, M), mul(t3, t3, p, M), p, M)
        t44 = mul(mul(t4, t4, p, M), mul(t4, t4, p, M), p, M)
        t24 = [(x - y) % p for x, y in zip(t34, t44)]      # θ₂⁴ = θ₃⁴ − θ₄⁴
        A = [0] * M
        pw2 = [1] + [0] * (M - 1)
        for i in range(h + 1):
            pw3 = [1] + [0] * (M - 1)
            for _ in range(h - i):
                pw3 = mul(pw3, t34, p, M)
            A = [(x + math.comb(h, i) ** 2 * y) % p for x, y in zip(A, mul(pw2, pw3, p, M))]
            pw2 = mul(pw2, t24, p, M)
        tot += 1
        ok += A == [1] + [0] * (M - 1)
        cs = [math.comb(2 * n, n) ** 2 * pow(16, -n % (p - 1), p) % p for n in range(3 * p)]
        Hp = [math.comb(h, i) ** 2 % p for i in range(h + 1)]
        Fp = [0] * (3 * p)
        for n in range(3):
            Fp[n * p] = cs[n]
        tot += 1
        ok += all((cs[n] - sum(Hp[i] * Fp[n - i] for i in range(min(h, n) + 1))) % p == 0 for n in range(3 * p))
    return ok, tot


def main():
    print(f"(a) Jacobi and Ramanujan at two points: worst {mp.nstr(part_a(), 2)}")
    w, da, de = part_b()
    print(f"(b) 2E₂(2τ) − E₂(τ) = θ₂(2τ)⁴ + θ₃(2τ)⁴: worst {mp.nstr(w, 2)}; a(√−2) − (√2 − 1)/2: {mp.nstr(da, 2)}; "
          f"E₂*(√−2) − (θ₂⁴ + θ₃⁴)/4: {mp.nstr(de, 2)}")
    print(f"(c) modified-derivative lemma, n ≤ 8, nonholomorphic and holomorphic: {part_c()} of 16")
    om_ok, _, rows, Da = part_d()
    print(f"(d) Ω = 9B²x²/16: {om_ok}; Da = {sp.factor(Da)}; ϑ(f B^r P)/(f B^(r+1)) at δ = 0: {rows[0]}; at δ = 1: "
          f"{rows[1]}")
    ok, vals = part_e()
    print(f"(e) p_r(a) = 2^(−9r/2) q_r((2a + 1)/√2), r ≤ 12, both δ: {ok} of 26; at √−2: {vals[:6]}, …")
    okg, valsg = part_e(with_g=False)
    print(f"    g = 0 (control): {okg} of 26 agree; its values at √−2: {valsg[:4]}, …")
    ok, tot = part_f()
    okc, totc = part_f(shift=1)
    print(f"(f) D^h η³ ≡ 8^(−h) η³, θ₃^(4h) H_p(λ) ≡ 1 and F ≡ H_p F^p, p = 5, …, 31: {ok} of {tot}; 8^(−h+1) "
          f"(control): {okc} of {totc}, {totc - okc} failing")


if __name__ == "__main__":
    main()
