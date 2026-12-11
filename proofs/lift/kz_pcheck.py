"""Lemma 2 of the theta lines of (18): Katz's p-adic P at a CM test object equals the classical E2* value, mod P^2.

P in GV^2 has q-expansion E2 (Katz 5.7.8). In V/p^2 (q-expansion principle, Katz 5.2.1), with k = 2+p(p-1),
  E_k = (1+p) E2^[p] = (1+p)(E2 - p E2(q^p)),  E_{p-1}^p = 1,  P = E2^[p] + p Frob(P)   =>
  P = E_k/E_{p-1}^p + p (Frob P - P),   and mod p: P = eps := E_{p+1}/E_{p-1}.
Frob(P)(E,w) = P(E',w'), E' = E/(canonical subgroup), w' = pi-hat^* w (Katz 5.5.1, 5.10.1).
CM class number 1, maximal-or-not order O, prime P | p, P cap O = (alpha): E' = C/alpha^{-1}L, pi-hat = [p] so
(E',w') = (E, abar*w) and Frob(P)(E,w) = abar^{-2} P(E,w), abar a P-unit.
So the model is  M_P = E_k/E_{p-1}^p + p (abar^{-2} - 1) eps  (mod P^2), values at (E,w0) with E_4=a, E_6=b rational.
Claim: M_P == x2 := E2*(tau0)/c^2 (mod P^2), c^2 = a E6(tau0)/(b E4(tau0)), E2* = E2 - 3/(pi Im tau).
"""

import sys
from fractions import Fraction as Fr
import mpmath as mp
from sympy import isprime, sqrt_mod, Matrix, Rational

mp.mp.dps = 80


def sigma(n, k):
    return sum(d**k for d in range(1, n + 1) if n % d == 0)


def eis_q(k, N):
    """E_k with constant term 1, integer-friendly Fractions, N terms"""
    from sympy import bernoulli

    c = Fr(-2 * k) / Fr(int(bernoulli(k).p), int(bernoulli(k).q))
    return [Fr(1)] + [c * sigma(n, k - 1) for n in range(1, N)]


def mul(A, B, N):
    out = [Fr(0)] * N
    for i, x in enumerate(A):
        if x == 0:
            continue
        for j, y in enumerate(B[: N - i]):
            out[i + j] += x * y
    return out


_poly = {}


def eis_poly(k):
    """coefficients c[(i,j)] with E_k = sum c E4^i E6^j, 4i+6j=k"""
    if k in _poly:
        return _poly[k]
    mons = [(i, (k - 4 * i) // 6) for i in range(k // 4 + 1) if (k - 4 * i) % 6 == 0 and k - 4 * i >= 0]
    d = len(mons)
    E4, E6 = eis_q(4, d), eis_q(6, d)
    pw4 = [[Fr(1)] + [Fr(0)] * (d - 1)]
    pw6 = [[Fr(1)] + [Fr(0)] * (d - 1)]
    for _ in range(max(m[0] for m in mons)):
        pw4.append(mul(pw4[-1], E4, d))
    for _ in range(max(m[1] for m in mons)):
        pw6.append(mul(pw6[-1], E6, d))
    cols = [mul(pw4[i], pw6[j], d) for i, j in mons]
    Ek = eis_q(k, d)
    M = Matrix(d, d, lambda r, c: Rational(cols[c][r].numerator, cols[c][r].denominator))
    rhs = Matrix(d, 1, lambda r, c: Rational(Ek[r].numerator, Ek[r].denominator))
    sol = M.LUsolve(rhs)
    res = {mons[i]: Fr(int(sol[i].p), int(sol[i].q)) for i in range(d)}
    _poly[k] = res
    return res


def eis_val(k, a, b):
    return sum(c * Fr(a) ** i * Fr(b) ** j for (i, j), c in eis_poly(k).items())


def qser(tau, k, nmax=400):
    q = mp.exp(2j * mp.pi * tau)
    from sympy import bernoulli

    B = bernoulli(k)
    c = -2 * k / (mp.mpf(int(B.p)) / int(B.q))
    t = 0
    for n in range(1, nmax):
        t += sigma(n, k - 1) * q**n
    return 1 + c * t


def E2star(tau):
    q = mp.exp(2j * mp.pi * tau)
    t = sum(sigma(n, 1) * q**n for n in range(1, 400))
    return 1 - 24 * t - 3 / (mp.pi * mp.im(tau))


# class number one CM points: (name, D, tau0, j)
CM = {
    "D-7": (-7, (1 + mp.sqrt(-7)) / 2, -3375),
    "D-8": (-8, mp.sqrt(-2), 8000),
    "D-11": (-11, (1 + mp.sqrt(-11)) / 2, -32768),
    "D-16": (-16, mp.mpc(0, 0.5), 287496),
    "D-12": (-12, mp.sqrt(-3), 54000),
    "D-19": (-19, (1 + mp.sqrt(-19)) / 2, -884736),
    "D-16q": (-16, (1 + 1j) / 4, 287496),
    "D-16r": (-16, (mp.mpc(1, 2)) / 5, 287496),
    "D-28": (-28, (1 + mp.sqrt(-7)) / 2 * 0 + mp.sqrt(-7), 16581375),
}


def model_ab(j):
    r = Fr(j) / (Fr(j) - 1728)
    m = Fr(r.denominator, 1)
    a, b = r * m * m, r * m**3
    return a, b


def recog(x, D, tol=1e-40):
    """x in Q(sqrt D): find rationals (u,v) with x = u + v sqrt D"""
    sD = mp.sqrt(D)
    # solve using real and imaginary parts: x = u + v*sD, sD = i*sqrt|D|
    v = mp.im(x) / mp.sqrt(-D)
    u = mp.re(x)
    from fractions import Fraction

    fu = Fraction(str(mp.nstr(u, 60))).limit_denominator(10**12)
    fv = Fraction(str(mp.nstr(v, 60))).limit_denominator(10**12)
    err = abs(x - (mp.mpf(fu.numerator) / fu.denominator + mp.mpf(fv.numerator) / fv.denominator * sD))
    return fu, fv, err


def prime_ideal(D, p):
    """the two embeddings O_K -> Z/p^2 on sqrt D (D squarefree-ish disc): roots s of s^2 = D mod p^2"""
    r = sqrt_mod(D % p**2, p**2, all_roots=True)
    return sorted(r)


def run(name, plist):
    D, tau, j = CM[name]
    a, b = model_ab(j)
    E4, E6 = qser(tau, 4), qser(tau, 6)
    c2 = a * E6 / (b * E4)
    # consistency of the model
    chk = abs(E4 / c2**2 - mp.mpf(a.numerator) / a.denominator)
    x2 = E2star(tau) / c2
    u, v, err = recog(x2, D)
    print(f"{name}: a={a} b={b} model-check {mp.nstr(chk, 3)}  x2 = {u} + {v} sqrt({D}) (err {mp.nstr(err, 3)})")
    dsc = (a**3 - b**2) / 1728
    res = []
    for p in plist:
        if p < 5 or not isprime(p):
            continue
        if (D % p) == 0 or pow(D % p, (p - 1) // 2, p) != 1:
            continue
        if (dsc.numerator * dsc.denominator) % p == 0:
            continue
        k = 2 + p * (p - 1)
        Ek, Ep1, Epm = eis_val(k, a, b), eis_val(p + 1, a, b), eis_val(p - 1, a, b)
        if Epm.numerator % p == 0:
            continue  # supersingular/not ordinary
        mod = p**2

        def inv(f):
            return f.numerator * pow(f.denominator, -1, mod) % mod

        if Ek.denominator % p == 0 or Ep1.denominator % p == 0:
            print("  p", p, "denominator")
            continue
        eps = inv(Ep1) * pow(inv(Epm), -1, mod) % mod
        base = inv(Ek) * pow(pow(inv(Epm), p, mod), -1, mod) % mod
        npass = nctrl = 0
        out = []
        for s in prime_ideal(D, p):
            # embedding sqrt D -> s ; O-generator of the prime P is alpha with alpha in P, abar unit.
            # theta = (D + sqrt D)/2 is a generator of O (D = disc); alpha = x + y*theta with norm p, alpha = 0 mod P
            th = ((D + s) * pow(2, -1, mod)) % mod
            # find alpha = x + y*theta, N = x^2 + D... norm of x+y*theta: x^2 + x*y*(trace) + y^2*norm(theta), theta^2 -
            # D*theta + (D^2-D)/4 = 0
            tr, nm = D, (D * D - D) // 4
            alpha = None
            for y in range(-3 * p, 3 * p):
                for x in range(-3 * p, 3 * p):
                    if x * x + x * y * tr + y * y * nm == p or x * x + x * y * tr + y * y * nm == -p * 0:
                        if x * x + x * y * tr + y * y * nm == p and (x + y * th) % p == 0:
                            alpha = (x, y)
                            break
                if alpha:
                    break
            if alpha is None:
                out.append((s, "no alpha"))
                continue
            x_, y_ = alpha
            abar = (x_ + y_ * (tr - th)) % mod  # conjugate of theta is tr - theta
            ab_inv2 = pow(abar * abar, -1, mod)
            M = (base + p * (ab_inv2 - 1) * eps) % mod
            Mnofrob = base
            # target x2 in O/P^2 = Z/p^2:  u + v sqrt D
            tgt = (inv(u) + inv(v) * s) % mod
            ok = (M - tgt) % mod == 0
            ctrl = (Mnofrob - tgt) % mod == 0
            M1 = (base + p * (pow(abar, -1, mod) - 1) * eps) % mod  # abar^-1 for abar^-2
            M2 = (base + p * (abar * abar % mod - 1) * eps) % mod  # abar^2
            M3 = (base - p * (ab_inv2 - 1) * eps) % mod  # sign of the Frobenius term
            Mper = (tgt * pow(4, -1, mod)) % mod  # period off by a factor 2: x2/4
            nper = ((base + p * (ab_inv2 - 1) * eps) - Mper) % mod == 0
            ctrl = ctrl or nper or (M1 - tgt) % mod == 0 or (M2 - tgt) % mod == 0 or (M3 - tgt) % mod == 0
            npass += ok
            nctrl += ctrl
            out.append((s % p, ok, ctrl))
        res.append((p, npass, nctrl, len(out)))
        print(f"  p={p}: pass {npass}/{len(out)}  control(any wrong variant) {nctrl}/{len(out)}")
    return res


if __name__ == "__main__":
    names = sys.argv[1].split(",")
    plist = [int(x) for x in sys.argv[2].split(",")]
    tot = [0, 0, 0]
    for nm in names:
        for p, a_, c_, n in run(nm, plist):
            tot[0] += a_
            tot[1] += c_
            tot[2] += n
    print("TOTAL pass %d / %d ; control (no Frobenius term) passes %d" % (tot[0], tot[2], tot[1]))
