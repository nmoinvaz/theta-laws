"""The corollary of Lemma 2: (theta^j u)(E,w0,i) vs c^{-(1+2j)} (d^j u)(tau0) mod P^2, u = theta_3(2 tau)^2 of level 4,
weight 1.

Algebra (Katz 5.9.3, 1.5.12): theta F = D F + (w/12) P F with D the Serre derivative on true forms, and
theta(P) = (P^2 - E4)/12, D E4 = -E6/3, D E6 = -E4^2/2 (classical; Katz 1.5.32 / 1.4.12-16).
p-adic model: P -> M_P of kz_pcheck (Kummer + Frobenius, valid mod P^2). Complex side: P -> E2*(tau0).
All values at (E, w0) with E4 = a, E6 = b rational; u_i = D^i u normalised rho_i = c^{-2i} u_i(tau0)/u(tau0).
"""

import sys
from fractions import Fraction as Fr
import mpmath as mp
from sympy import isprime
import kz_pcheck as K

mp.mp.dps = 120
NQ = 600


def qs(tau):
    return mp.exp(2j * mp.pi * tau)


def u_series(N):
    th = [0] * N
    for n in range(-int(N**0.5) - 1, int(N**0.5) + 2):
        if n * n < N:
            th[n * n] += 1
    u = [0] * N
    for i, x in enumerate(th):
        if x:
            for j, y in enumerate(th):
                if y and i + j < N:
                    u[i + j] += x * y
    return u


def evalq(c, q):
    s = mp.mpf(0)
    for n in range(len(c) - 1, -1, -1):
        s = s * q + c[n]
    return s


def Dq(c, w, E2c):
    """Serre derivative q-series of c (weight w): n c_n - (w/12) (E2*c)_n  (exact Fractions)"""
    N = len(c)
    prod = [Fr(0)] * N
    for i, x in enumerate(E2c):
        if x == 0:
            continue
        for j, y in enumerate(c[: N - i]):
            prod[i + j] += x * y
    return [Fr(n) * c[n] - Fr(w, 12) * prod[n] for n in range(N)]


def form_series(name, N):
    """q-series (integer powers of q = e^{2 pi i tau}) and weight of the level-4 forms used"""

    def pw(c, e):
        out = [1] + [0] * (N - 1)
        for _ in range(e):
            nxt = [0] * N
            for i, x in enumerate(out):
                if x:
                    for j, y in enumerate(c):
                        if y and i + j < N:
                            nxt[i + j] += x * y
            out = nxt
        return out

    th3 = [0] * N
    th4 = [0] * N
    th2 = [0] * N  # theta_3(2tau), theta_4(2tau), theta_2(2tau)/q^(1/4) = sum q^(n^2+n)
    for n in range(-int(N**0.5) - 2, int(N**0.5) + 3):
        if n * n < N:
            th3[n * n] += 1
            th4[n * n] += (-1) ** n
        if n * n + n < N:
            th2[n * n + n] += 1
    if name == "u":
        return pw(th3, 2), 1
    if name == "g":
        return pw(th3, 4), 2
    if name == "t4":
        return pw(th4, 4), 2
    if name == "t2":
        return [0] + [x for x in pw(th2, 4)[: N - 1]], 2  # theta_2(2tau)^4 = 16 q (sum q^(n^2+n))^4
    raise ValueError(name)


def run(tag, D, tau0, jj, plist, J, fname="u"):
    N = 220
    a, b = K.model_ab(jj)
    E4, E6 = K.qser(tau0, 4), K.qser(tau0, 6)
    c2 = a * E6 / (b * E4)
    q = qs(tau0)
    E2c = [Fr(1)] + [Fr(-24 * K.sigma(n, 1)) for n in range(1, N)]
    u0s, w0 = form_series(fname, N)
    u0 = [Fr(x) for x in u0s]
    us = [u0]
    for i in range(J):
        us.append(Dq(us[-1], w0 + 2 * i, E2c))
    uval = [evalq(c, q) for c in us]
    rho = [uval[i] / uval[0] / c2**i for i in range(J + 1)]
    # complex side: d^j u via explicit Maass formula, independent of the polynomial algebra
    y = mp.im(tau0)

    def Dn(c, n):
        return evalq([Fr(m) ** n * c[m] for m in range(len(c))], q)

    tgt = []
    for j in range(J + 1):
        s = 0
        for r in range(j + 1):
            s += (
                (-1) ** r
                * mp.binomial(j, r)
                * mp.factorial(w0 + j - 1)
                / mp.factorial(w0 + j - r - 1)
                / (4 * mp.pi * y) ** r
                * Dn(u0, j - r)
            )
        tgt.append(s / uval[0] / c2**j)
    # polynomial algebra for theta^j u / u, as polynomial in P, E4, E6, rho_i: evaluate by recursion on values with a
    # formal P
    # represent elements as dict: monomial (iP, i4, i6, iu) -> coeff, with u_i as symbol list; use sympy
    import sympy as sp

    P, e4, e6 = sp.symbols("P e4 e6")
    U = sp.symbols("u0:%d" % (J + 2))

    def th(F, w):
        """theta on a homogeneous element F of weight w (P weight 2, e4 4, e6 6, u_i 1+2i)"""
        d = sp.diff
        res = d(F, P) * (P**2 - e4) / 12 + d(F, e4) * (-e6 / 3 + P * e4 / 3) + d(F, e6) * (-(e4**2) / 2 + P * e6 / 2)
        for i in range(J + 1):
            res += d(F, U[i]) * (U[i + 1] + sp.Rational(w0 + 2 * i, 12) * P * U[i])
        return sp.expand(res)  # weight w is accounted for by the P*H term

    # theta F = D F + (w/12) P F: the formulas above already contain the (weight_i/12) P term of each generator
    F = U[0]
    polys = [F]
    for j in range(J):
        F = th(F, 1 + 2 * j)
        polys.append(F)
    # complex check: P -> E2*/c2, e4 -> a, e6 -> b, u_i -> rho_i * u0  (u0=1 after dividing; homogeneous normalisation
    # c=1)
    E2s = K.E2star(tau0) / c2
    sub_c = {P: E2s, e4: mp.mpf(a.numerator) / a.denominator, e6: mp.mpf(b.numerator) / b.denominator}
    sub_c.update({U[i]: rho[i] for i in range(J + 1)})
    cerr = []
    for j in range(J + 1):
        val = sp.lambdify(list(sub_c.keys()), polys[j], "mpmath")(*sub_c.values())
        cerr.append(abs(val - tgt[j]))
    print(f"{tag}: complex side, polynomial algebra vs explicit Maass formula, max error {mp.nstr(max(cerr), 3)}")
    # rational recognition of rho_i, tgt_j
    sD = mp.sqrt(D)

    def rat(x):
        u = Fr(str(mp.nstr(mp.re(x), 90))).limit_denominator(10**20)
        v = Fr(str(mp.nstr(mp.im(x) / mp.im(sD), 90))).limit_denominator(10**20)
        return (u, v), abs(x - (mp.mpf(u.numerator) / u.denominator + mp.mpf(v.numerator) / v.denominator * sD))

    rr = [rat(r) for r in rho]
    print(
        "  rho_i recognised in Q(sqrt D), max error",
        mp.nstr(max(e for _, e in rr), 3),
        " rho:",
        [(str(f[0]), str(f[1])) for f, _ in rr[:3]],
    )
    tg = [rat(t) for t in tgt]
    print("  target recognised, max error", mp.nstr(max(e for _, e in tg), 3))
    dsc = (a**3 - b**2) / 1728
    tot = [0, 0, 0, 0]
    for p in plist:
        if p < 5 or not isprime(p):
            continue
        if pow(D % p, (p - 1) // 2, p) != 1:
            continue
        if (dsc.numerator * dsc.denominator) % p == 0:
            continue
        k = 2 + p * (p - 1)
        Ek, Ep1, Epm = K.eis_val(k, a, b), K.eis_val(p + 1, a, b), K.eis_val(p - 1, a, b)
        if Epm.numerator % p == 0:
            continue
        mod = p * p

        def inv(f):
            return f.numerator * pow(f.denominator, -1, mod) % mod

        if any(g.denominator % p == 0 for (f, _) in rr + tg for g in f):
            print("  p", p, "denominator in rho/target")
            continue
        eps = inv(Ep1) * pow(inv(Epm), -1, mod) % mod
        base = inv(Ek) * pow(pow(inv(Epm), p, mod), -1, mod) % mod
        for s in K.prime_ideal(D, p):

            def emb(f, s=s):
                return (inv(f[0]) + inv(f[1]) * s) % mod

            tr, nm = D, (D * D - D) // 4
            th_ = ((D + s) * pow(2, -1, mod)) % mod
            alpha = None
            for yy in range(-3 * p, 3 * p):
                for xx in range(-3 * p, 3 * p):
                    if xx * xx + xx * yy * tr + yy * yy * nm == p and (xx + yy * th_) % p == 0:
                        alpha = (xx, yy)
                        break
                if alpha:
                    break
            abar = (alpha[0] + alpha[1] * (tr - th_)) % mod
            ab2 = pow(abar * abar, -1, mod)
            models = {
                "model": (base + p * (ab2 - 1) * eps) % mod,
                "nofrob": base,
                "abar^-1": (base + p * (pow(abar, -1, mod) - 1) * eps) % mod,
                "E_{p+1}": inv(Ep1) * pow(inv(Epm), 1, mod) % mod,
            }  # P mod p only
            res = {}
            for nm_, Pm in models.items():
                vals = {P: Pm, e4: inv(a), e6: inv(b)}
                vals.update({U[i]: emb(rr[i][0]) for i in range(J + 1)})
                ok = 0
                perj = []
                for j in range(1, J + 1):
                    v = int(sp.Poly(polys[j], *vals.keys()).as_expr().subs(vals)) if False else None
                    v = polys[j].subs(vals)
                    v = sp.Rational(v)
                    vv = int(v.p) * pow(int(v.q), -1, mod) % mod
                    ok += (vv - emb(tg[j][0])) % mod == 0
                    perj.append(int((vv - emb(tg[j][0])) % mod == 0))
                res[nm_] = ok
                res[nm_ + "_perj"] = perj
            tot[0] += res["model"]
            tot[1] += J
            tot[2] += max(res["nofrob"], res["abar^-1"], res["E_{p+1}"])
            print(
                f"  p={p} embedding {s % p}: j=1..{J}: model {res['model']}/{J}   controls: no Frobenius "
                f"{res['nofrob']}, abar^-1 {res['abar^-1']}, P=E_(p+1)/E_(p-1) {res['E_{p+1}']}  [per-j: nofrob "
                f"{res['nofrob_perj']}]"
            )
    print(f"  TOTAL {tag}: model passes {tot[0]}/{tot[1]}; best-control passes {tot[2]}")
    return tot


if __name__ == "__main__":
    name = sys.argv[1]
    plist = [int(x) for x in sys.argv[2].split(",")]
    J = int(sys.argv[3])
    fname = sys.argv[4] if len(sys.argv) > 4 else "u"
    D, tau0, jj = K.CM[name]
    run(name + " / form " + fname, D, tau0, jj, plist, J, fname)
