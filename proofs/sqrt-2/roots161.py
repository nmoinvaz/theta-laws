"""Checks of the proof of the roots of unity in laws (161) and (162), proofs/sqrt-2.md.

M = Q(ζ₈) = K(√2), K = Q(√−2), τ the generator of Gal(M/K), ζ₈ ↦ ζ₈³. ε = 1 + √2, γ = 2/ε, δ = 8/ε and
κ = √2 (1 − ζ₈). For λ = x + y√−2 with x ≡ 1, 3 mod 8 of norm n, (161) and (162) over (160) are
W(λ) = c(λ) Ω(n) and W₃(λ) = c₃(λ) Ω₃(n), with c, c₃ ∈ μ₈ read from λ mod 16 and

  Ω(n) = γ^((n−1)/4) at n ≡ 1, γ^((n+1)/4)/√−2 at n ≡ 3 mod 8
  Ω₃(n) = δ^((n−1)/8) at n ≡ 1, κ δ^((n−3)/8) at n ≡ 3 mod 8.

  (a) M(γ^(1/4)) and M(δ^(1/8)) are abelian over K: τ(γ)/γ³ = ((1 + i)/γ)⁴ and τ(δ)/δ³ = ((1 + ζ₈)/2)⁸, with
      PARI's conductors, which divide (√−2)⁷ and (√−2)⁹ | 32
  (b) the prime case: W(λ) ≡ 1 and W₃(λ) ≡ 1 modulo every prime of M above λ, at every prime p ≡ 1, 3 mod 8
      below the bound and both λ, and the classes of λ mod 32 up to sign that these primes reach
  (c) the composite step: c(λ₁λ') = c(λ₁)^(n') c(λ') at p₁ ≡ 1, c(λ₁) τc(λ') at p₁ ≡ 3 and n' ≡ 1, and
      c(λ₁)⁻¹ τc(λ') at p₁ ≡ 3 and n' ≡ 3 mod 8; c₃ the same, with c₃(λ₁)³ τc₃(λ') ζ₀⁻¹ in the last case,
      ζ₀ = δ/(κ³ τκ); at all classes of λ₁ and λ' mod 16
  (d) the congruence the composite step needs, W(λ₁λ') ≡ W(λ₁) Frob W(λ') and the same for W₃ modulo every
      prime above λ₁, at the pairs of a prime λ₁ and a λ' of the laws with n = p₁n' below the bound

Controls: no τ in (c) and (d); ζ₈^(xy) for ζ₈^(−xy) in (b).

usage: uv run --with numpy --with cypari2 python proofs/sqrt-2/roots161.py [--max-p 50000] [--max 2000]
"""

import argparse
import itertools
import pathlib
import sys
from fractions import Fraction

import cypari2

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "laws"))
from common import isprime  # noqa: E402
from sqrt2 import lam, moduli, roots  # noqa: E402


# M = Q(ζ), ζ⁴ = −1, as coefficient 4-tuples of 1, ζ, ζ², ζ³
def mul(a, b):
    c = [Fraction(0)] * 4
    for i in range(4):
        for j in range(4):
            k = i + j
            c[k % 4] += (a[i] * b[j]) * (1 if k < 4 else -1)
    return tuple(c)


def add(a, b):
    return tuple(s + t for s, t in zip(a, b))


def sc(a, s):
    return tuple(Fraction(s) * t for t in a)


def conj_all(a):
    """the product of the other three conjugates, so a · conj_all(a) = N(a) ∈ Q"""
    out = (Fraction(1), 0, 0, 0)
    for k in (3, 5, 7):
        out = mul(out, gal(a, k))
    return out


def gal(a, k):
    """ζ ↦ ζ^k"""
    c = [Fraction(0)] * 4
    for i in range(4):
        e = i * k % 8
        c[e % 4] += a[i] * (1 if e < 4 else -1)
    return tuple(c)


def inv(a):
    o = conj_all(a)
    nrm = mul(a, o)[0]
    return sc(o, Fraction(1) / nrm)


def pw(a, e):
    if e < 0:
        a, e = inv(a), -e
    r = ONE
    while e:
        if e & 1:
            r = mul(r, a)
        a = mul(a, a)
        e >>= 1
    return r


def tau(a):
    return gal(a, 3)


ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
Z = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
IM = pw(Z, 2)
S2 = add(Z, sc(pw(Z, 3), -1))
SM2 = add(Z, pw(Z, 3))
EPS = add(ONE, S2)
GAM = sc(inv(EPS), 2)
DEL = sc(inv(EPS), 8)
KAP = mul(S2, add(ONE, sc(Z, -1)))


def zpow(j):
    return pw(Z, j % 8)


def mu8(a):
    """j with a = ζ^j, or None"""
    for j in range(8):
        if a == zpow(j):
            return j
    return None


def chi8(x):
    return 1 if x % 8 in (1, 7) else -1


def chi4(x):
    return 1 if x % 4 == 1 else -1


def sigma(x, y):
    """(160): λ R = σ (√−2)^m"""
    return chi4(x) * (1 if y % 4 == 0 else -1) if y % 2 == 0 else -chi4(y)


def norm_lam(x, y):
    return (x, y) if x % 8 in (1, 3) else (-x, -y)


def c161(x, y, sgn=-1):
    """c(λ) = χ₈(x) σ ζ^(−xy), as an exponent of ζ"""
    return (sgn * x * y + (0 if chi8(x) * sigma(x, y) == 1 else 4)) % 8


def c162(x, y):
    """c₃(λ) = s_n σ ζ^(xy/2) at n ≡ 1 and σ ζ^((xy−1)/2) at n ≡ 3 mod 8"""
    n = x * x + 2 * y * y
    if n % 8 == 1:
        s = (-1) ** ((n - 1) // 8) * sigma(x, y)
        e = x * y // 2
    else:
        s = sigma(x, y)
        e = (x * y - 1) // 2
    return (e + (0 if s == 1 else 4)) % 8


class Res:
    """M modulo the primes above λ: F_p[t]/(t² − bt − 1), t = ζ, b ≡ √−2"""

    def __init__(self, p, b):
        self.p, self.b = p, b % p

    def red(self, a):
        p, b = self.p, self.b
        v = [t.numerator * pow(t.denominator, -1, p) % p for t in a]
        # t² = bt + 1, t³ = −t + b
        return ((v[0] + v[2] + v[3] * b) % p, (v[1] + v[2] * b - v[3]) % p)

    def mul(self, u, v):
        p, b = self.p, self.b
        s = u[1] * v[1]
        return ((u[0] * v[0] + s) % p, (u[0] * v[1] + u[1] * v[0] + s * b) % p)

    def pw(self, u, e):
        if e < 0:
            # u (u0 + u1 b − u1 t) = N(u) with N(u) = u0² + u0 u1 b − u1²
            nrm = (u[0] * u[0] + u[0] * u[1] * self.b - u[1] * u[1]) % self.p
            k = pow(nrm, -1, self.p)
            u, e = ((u[0] + u[1] * self.b) * k % self.p, -u[1] * k % self.p), -e
        r = (1, 0)
        while e:
            if e & 1:
                r = self.mul(r, u)
            u = self.mul(u, u)
            e >>= 1
        return r


def W(r, x, y, sgn=-1, frob=False):
    """W(λ), or τW(λ) with frob, modulo the primes of r"""
    f = tau if frob else (lambda a: a)
    n = x * x + 2 * y * y
    c = r.red(f(zpow(c161(x, y, sgn))))
    if n % 8 == 1:
        return r.mul(c, r.pw(r.red(f(GAM)), (n - 1) // 4))
    return r.mul(r.mul(c, r.pw(r.red(f(GAM)), (n + 1) // 4)), r.red(inv(SM2)))


def W3(r, x, y, frob=False):
    f = tau if frob else (lambda a: a)
    n = x * x + 2 * y * y
    c = r.red(f(zpow(c162(x, y))))
    if n % 8 == 1:
        return r.mul(c, r.pw(r.red(f(DEL)), (n - 1) // 8))
    return r.mul(r.mul(c, r.pw(r.red(f(DEL)), (n - 3) // 8)), r.red(f(KAP)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-p", type=int, default=50000)
    ap.add_argument("--max", type=int, default=2000)
    args = ap.parse_args()

    # (a)
    one_i = add(ONE, IM)
    ab4 = mul(tau(GAM), inv(pw(GAM, 3))) == pw(mul(one_i, inv(GAM)), 4)
    u = sc(add(ONE, Z), Fraction(1, 2))
    ab8 = mul(tau(DEL), inv(pw(DEL, 3))) == pw(u, 8)
    ctl8 = mul(tau(EPS), inv(pw(EPS, 3))) == pw(u, 8)
    pari = cypari2.Pari()
    pari.allocatemem(10**9, silent=True)
    K = pari("bnfinit(y^2 + 2, 1)")
    f4 = pari.rnfconductor(K, pari("x^8 + 4*x^4 - 4"), 1)
    f8 = pari.rnfconductor(K, pari("x^16 + 16*x^8 - 64"), 1)
    fe = pari.rnfconductor(K, pari("x^16 - 2*x^8 - 1"), 1)
    print(f"(a) τ(γ)/γ³ = ((1 + i)/γ)⁴: {ab4}; τ(δ)/δ³ = ((1 + ζ₈)/2)⁸: {ab8} (control ε for δ: {ctl8}); "
          f"PARI conductor of K(γ^(1/4)): {pari.idealnorm(K, f4[0][0])} = N((√−2)^6), "
          f"of K(δ^(1/8)): {pari.idealnorm(K, f8[0][0])} = N((√−2)^8); K(ε^(1/8)) abelian (control): {fe != 0}")

    # (b)
    good = good3 = ctl = tot = 0
    classes = set()
    for p in range(3, args.max_p, 2):
        if p % 8 not in (1, 3) or not isprime(p):
            continue
        for b in {t for t in range(p) if (t * t + 2) % p == 0}:
            x, y = lam(p, b)
            r = Res(p, b)
            tot += 1
            good += W(r, x, y) == (1, 0)
            good3 += W3(r, x, y) == (1, 0)
            ctl += W(r, x, y, 1) == (1, 0)
            xs, ys = x % 32, y % 32
            classes.add(min((xs, ys), ((-x) % 32, (-y) % 32)))
    print(f"(b) primes p ≡ 1, 3 mod 8 below {args.max_p:,}, both λ: W ≡ 1 at {good} of {tot}, W₃ ≡ 1 at {good3} "
          f"of {tot} (control ζ₈^(xy): {ctl}); classes of λ mod 32 up to sign reached: {len(classes)} of 256")

    # (c)
    zeta0 = mu8(mul(DEL, inv(mul(pw(KAP, 3), tau(KAP)))))
    reps = sorted({min(((x, y), ((-x) % 16, (-y) % 16))) for x in range(1, 16, 2) for y in range(16)})
    ok = ok3 = ctlc = pairs = 0
    for (x1, y1), (x2, y2) in itertools.product(reps, reps):
        a1, b1 = norm_lam(x1, y1)
        a2, b2 = norm_lam(x2, y2)
        p1, n2 = (a1 * a1 + 2 * b1 * b1) % 16, (a2 * a2 + 2 * b2 * b2) % 16
        x, y = norm_lam((a1 * a2 - 2 * b1 * b2) % 16, (a1 * b2 + a2 * b1) % 16)
        c1, c2, c = c161(a1, b1), c161(a2, b2), c161(x, y)
        d1, d2, d = c162(a1, b1), c162(a2, b2), c162(x, y)
        pairs += 1
        if p1 % 8 == 1:
            want, want3 = (n2 * c1 + c2) % 8, (n2 * d1 + d2) % 8
            wctl = want
        elif n2 % 8 == 1:
            want, want3 = (c1 + 3 * c2) % 8, (d1 + 3 * d2) % 8
            wctl = (c1 + c2) % 8
        else:
            want, want3 = (-c1 + 3 * c2) % 8, (3 * d1 + 3 * d2 - zeta0) % 8
            wctl = (-c1 + c2) % 8
        ok += c == want
        ok3 += d == want3
        ctlc += c == wctl
    print(f"(c) ζ₀ = δ/(κ³ τκ) = ζ₈^{zeta0}; the composite identities at all {pairs} pairs of classes mod 16 up to "
          f"sign: c at {ok}, c₃ at {ok3} (control, no τ: {ctlc})")

    # (d)
    ok = ok3 = ctld = tot = 0
    for n, fs in moduli(args.max, True):
        for bb in roots(n):
            x, y = lam(n, bb)
            for p1 in fs:
                n2 = n // p1
                x1, y1 = lam(p1, bb)
                x2, y2 = lam(n2, bb)
                r = Res(p1, bb)
                fr = p1 % 8 == 3
                tot += 1
                ok += W(r, x, y) == r.mul(W(r, x1, y1), W(r, x2, y2, frob=fr))
                ok3 += W3(r, x, y) == r.mul(W3(r, x1, y1), W3(r, x2, y2, frob=fr))
                ctld += W(r, x, y) == r.mul(W(r, x1, y1), W(r, x2, y2))
    print(f"(d) composite n below {args.max:,}, each prime p₁ | n: W(λ) ≡ W(λ₁) Frob W(λ') at {ok} of {tot}, "
          f"W₃ at {ok3} of {tot} (control, no Frob: {ctld})")


if __name__ == "__main__":
    main()
