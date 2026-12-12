"""(24) and (25) on the theta side. With m = (p − 1)/8, φ = (·/π_p)_4, Θ = θ_0, 𝔓 | π̄_p (i ↦ −b), and at z = τ_p
(f = θ_3, n = 8) or z = τ_p + ½ (f = θ_4, n = 2):

    (Q) φ(k) ≡ k^(6m) and φ̄(k) ≡ k^(2m) mod 𝔓, so ϑ_φ ϑ_φ̄ ≡ D^(3m)Θ · D^mΘ coefficientwise;
    (D) ∂^jΘ(z) = 2^j π_p^(1+4j) f(i) θ_3(i)^(4j) t_j with t_j = T^(j)_f(i) = ∂^j f(i) / (f(i) θ_3(i)^(4j)), j = m, 3m;
    (H) u = E_{p−1}(z) / (θ_3(i)^(2(p−1)) π_p^(2(p−1))) is rational and ≡ π_p mod 𝔓;
    (X) the comparison ϑ_φ ϑ_φ̄ E_{p−1} ≡ ∂^(3m)Θ ∂^mΘ mod 𝔓, which after (D) and (H) reads
        n·V·u ≡ 2^(4m) π_p t_m t_(3m)  with V = ϑ_φ ϑ_φ̄(z) / (n f(i)² π_p), the U of (24) or W of (25).

Controls: (Q), (H) and (X) at the other prime, i ↦ +b; (D) with θ_3 and θ_4 swapped.
usage: python comparison.py p1 p2 ...   (p ≡ 1 mod 8)
"""

import os
import sys
from fractions import Fraction

import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "katz"))
from chain_check import D_vals, dpow  # noqa: E402
from square import cases  # noqa: E402


def bern_frac(k):
    B = [Fraction(1)]
    for n in range(1, k + 1):
        B.append(-sum(Fraction(mp.binomial(n + 1, j)) * B[j] for j in range(n)) / (n + 1))
    return B[k]


def eis(z, k):
    """E_k(z) of level 1, constant term 1, after moving z into the fundamental domain"""
    fac = mp.mpc(1)
    for _ in range(200):
        z = z - mp.nint(z.real)
        if abs(z) >= 1:
            break
        fac *= z**k  # E(−1/z) = z^k E(z)
        z = -1 / z
    c = -2 * k / bern_frac(k)
    q = mp.e ** (2j * mp.pi * z)
    N = int((mp.mp.dps + 10) * 2.31 / (2 * mp.pi * z.imag) + 8 * k) + 10
    tot, qn = mp.mpc(1), mp.mpc(1)
    for n in range(1, N + 1):
        qn *= q
        s = sum(mp.mpf(d) ** (k - 1) for d in range(1, n + 1) if n % d == 0)
        tot += mp.mpf(c.numerator) / c.denominator * s * qn
    return tot / fac


def gauss_rat(z, dps):
    d = 10 ** (dps // 2 - 8)
    fr = Fraction(mp.nstr(z.real, dps - 5)).limit_denominator(d)
    fi = Fraction(mp.nstr(z.imag, dps - 5)).limit_denominator(d)
    err = max(abs(mp.mpf(fr.numerator) / fr.denominator - z.real), abs(mp.mpf(fi.numerator) / fi.denominator - z.imag))
    ok = max(fr.denominator, fi.denominator) < 10 ** (dps // 2 - 25)
    return fr, fi, (err if ok else mp.mpf(1))


def at(z, p, r, g):
    """z = fr + i·fi at the prime of Z[i] over p with i ↦ r, where the Gaussian integer g is a unit there;
    None if z is not integral there"""
    fr, fi = z
    den = fr.denominator * fi.denominator // __import__("math").gcd(fr.denominator, fi.denominator)
    A, B = fr.numerator * (den // fr.denominator), fi.numerator * (den // fi.denominator)
    e = 0
    while den % p == 0:
        den //= p
        e += 1
    gx, gy = g
    for _ in range(e):  # α·g/p = α/ḡ
        A, B = A * gx - B * gy, A * gy + B * gx
        if A % p or B % p:
            return None
        A, B = A // p, B // p
    gr = (gx + gy * r) % p
    if gr == 0 or den % p == 0:
        return None
    return (A + B * r) * pow(den * pow(gr, e, p), -1, p) % p


def main(plist):
    tally = {"Q": [0, 0, 0], "D": [0, 0, 0], "X": [0, 0, 0], "H": [0, 0, 0]}
    for p, b, pi_ in cases(max(plist) + 1, True):
        if p not in plist:
            continue
        m = (p - 1) // 8
        r, r2 = (-b) % p, b % p
        x, y = pi_
        # φ(k) = i^t with b^t ≡ k^(2m) mod p, since i ≡ b mod π_p
        pw = [pow(b, t, p) for t in range(4)]
        tphi = [None] + [pw.index(pow(k, 2 * m, p)) for k in range(1, p)]
        okq = all(
            pow(r, tphi[k], p) == pow(k, 6 * m, p) and pow(r, (4 - tphi[k]) % 4, p) == pow(k, 2 * m, p)
            for k in range(1, p)
        )
        ctq = all(pow(r2, tphi[k], p) == pow(k, 6 * m, p) for k in range(1, p))
        tally["Q"][0] += okq
        tally["Q"][1] += 1
        tally["Q"][2] += ctq
        dps = 80 + 3 * p
        mp.mp.dps = dps + 120 + 4 * 3 * m
        I = mp.mpc(0, 1)  # noqa: E741
        pic = mp.mpc(x, y)
        th3i, th4i = mp.jtheta(3, 0, mp.e ** (-mp.pi)), mp.jtheta(4, 0, mp.e ** (-mp.pi))
        for name, z, fi_, n in (
            ("τ_p", mp.mpc(b, 1) / (2 * p * p), th3i, 8),
            ("τ_p + ½", mp.mpc(b, 1) / (2 * p * p) + mp.mpf(1) / 2, th4i, 2),
        ):
            q = mp.e ** (2j * mp.pi * z)
            K = int(mp.sqrt((mp.mp.dps + 12 * m) * 2.31 / (2 * mp.pi * z.imag))) + 20
            vphi = sum(I ** tphi[k % p] * q ** (k * k) for k in range(-K, K + 1) if k % p)
            vphib = sum(I ** ((4 - tphi[k % p]) % 4) * q ** (k * k) for k in range(-K, K + 1) if k % p)
            Dv = D_vals(z, 0.5, 3 * m, K)
            t = {}
            for j in (m, 3 * m):
                d = dpow(Dv, mp.mpf(1) / 2, j, z)
                t[j] = gauss_rat(d / (2**j * pic ** (1 + 4 * j) * fi_ * th3i ** (4 * j)), dps)
            V = gauss_rat(vphi * vphib / (n * fi_**2 * pic), dps)
            u = gauss_rat(eis(z, p - 1) / (th3i ** (2 * (p - 1)) * pic ** (2 * (p - 1))), dps)
            # ∂^j f(τ) = 2^(−j) ∂^jΘ(τ/2) for f(τ) = Θ(τ/2), and θ_4(τ) = θ_3(τ + 1)
            z0 = I / 2 if n == 8 else (1 + I) / 2
            K0 = int(mp.sqrt((mp.mp.dps + 12 * m) * 2.31 / (2 * mp.pi * z0.imag))) + 20
            D0 = D_vals(z0, 0.5, 3 * m, K0)
            T = {j: dpow(D0, mp.mpf(1) / 2, j, z0) / (2**j * fi_ * th3i ** (4 * j)) for j in (m, 3 * m)}
            zs, fs = ((1 + I) / 2, th4i) if n == 8 else (I / 2, th3i)
            Ds = D_vals(zs, 0.5, 3 * m, K0)
            Ts = {j: dpow(Ds, mp.mpf(1) / 2, j, zs) / (2**j * fs * th3i ** (4 * j)) for j in (m, 3 * m)}
            tally["D"][2] += all(
                abs(mp.mpf(t[j][0].numerator) / t[j][0].denominator - Ts[j]) < mp.mpf(10) ** (-(dps // 2))
                for j in (m, 3 * m)
            )
            tally["D"][1] += 1
            tally["D"][0] += all(w[2] < mp.mpf(10) ** (-(dps // 2)) and w[1] == 0 for w in (t[m], t[3 * m])) and all(
                abs(mp.mpf(t[j][0].numerator) / t[j][0].denominator - T[j]) < mp.mpf(10) ** (-(dps // 2))
                for j in (m, 3 * m)
            )
            if max(w[2] for w in (t[m], t[3 * m], V, u)) > mp.mpf(10) ** (-(dps // 2)) or V[1] or u[1]:
                print(f"p={p} {name}: not reconstructed", flush=True)
                continue
            V0, u0, tm, t3 = V[0], u[0], t[m][0], t[3 * m][0]
            hok = at((u0, Fraction(0)), p, r, (x, y)) == (x + y * r) % p
            hct = at((u0, Fraction(0)), p, r2, (x, -y)) == (x + y * r2) % p
            lhs = n * V0 * u0
            rhs = (Fraction(2 ** (4 * m)) * x * tm * t3, Fraction(2 ** (4 * m)) * y * tm * t3)
            diff = (lhs - rhs[0], -rhs[1])
            xok = at(diff, p, r, (x, y)) == 0
            xct = at(diff, p, r2, (x, -y)) == 0
            for key, ok, ct in (("H", hok, hct), ("X", xok, xct)):
                tally[key][0] += ok
                tally[key][1] += 1
                tally[key][2] += ct
            print(
                f"p={p} {name}: V = {V0}, t_m = {tm}, t_3m = {t3}, u = {u0}; (H) {hok}, control {hct}; "
                f"(X) {xok}, control {xct}",
                flush=True,
            )
    for key, text, control in (
        ("Q", "φ ≡ k^(6m), φ̄ ≡ k^(2m) at 𝔓", "at the other prime"),
        ("D", "t_j = T^(j)_f(i), rational", "θ_3 ↔ θ_4"),
        ("H", "u rational, ≡ π_p mod 𝔓", "at the other prime"),
        ("X", "n·V·u ≡ 2^(4m) π_p t_m t_3m mod 𝔓", "at the other prime"),
    ):
        ok, n, ct = tally[key]
        print(f"({key}) {text}: {ok} of {n}; control, {control}: {ct} of {n}")


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]])
