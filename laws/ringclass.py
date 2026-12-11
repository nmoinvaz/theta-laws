"""Law 19: ring class twists of y² = x³ + 1 and y² = x³ − 8, and the class identity behind them.

    (19) L(E ⊗ φ, 1) = π·|θ_φ(τ)|²/(√(9 + 6√3)·p),   L(E⁽⁻²⁾ ⊗ φ, 1) = π·|θ_φ(τ + ½)|²/(12^(1/4)·p)

Here p ≡ 1 mod 3 is prime, b odd with b² ≡ −3 mod 4p², τ = (b + √−3)/(2p²), q the prime of Z[ω] of norm p with
q² | (b − √−3)/2, φ a nontrivial character of (Z/p)* trivial on the cube roots of unity, θ_φ(τ) = Σ_k φ(k)·e(k²τ),
E: y² = x³ + 1 and E⁽⁻²⁾: y² = x³ − 8. E ⊗ φ is the Hecke L-series Σ ψ(𝔞)·φ(β̄/β mod q)·N𝔞^(−s) over ideals
𝔞 = (β) prime to 6p, with ψ(𝔞) the generator ≡ 1 mod 2√−3; E⁽⁻²⁾ ⊗ φ multiplies its coefficients by (−2/N𝔞).
For φ = (·/p) and p ≡ 1 mod 12 these are the first lines of (9) and (10). For odd φ both sides vanish.

The proof of the first line, but for one step:

    Hecke   L(E ⊗ φ, 1) = Σ_λ φ(λ̄/λ)·E(𝔟_λ), over the p − 1 lines λ of Z[ω]/p other than q and q̄, with
            𝔟_λ = Zλ + pZ[ω] and E(𝔟) = Σ_{β ∈ 𝔟, β ≡ 1 mod 2√−3} 1/β̄ (Hecke's limit). For λ = x + ω, x ≡ 2 mod 3,
            E(𝔟_λ) = π/(3√3·p)·conj G((x + ω)/p), and E(𝔟_1) = π/(3√3)·conj G(p(ω − 1)), where
            G(z) = Θ_K(2z/3) + Θ_K(z/3)/2 and Θ_K(z) = Σ_{m,n} e((m² + mn + n²)z).
    class   p·√(9 + 6√3)/π·Σ_{ε³=1} E(𝔟_{ελ}) = Σ_{t³=1} Σ_{k ≡ t·u·l mod p} e(k²τ − l²τ̄),  u = λ̄/λ mod q.

Summing the class identity against φ gives the law. The class identity is checked here, not proved. Poisson
summation along (p, p) gives, for u ≠ 1 and h ≡ (1 + u)/(1 − u) mod p odd,

    Σ_{k ≡ ul} e(k²τ − l²τ̄) = (2√3)^(−1/2)·Σ_{m,t} e^(πi·htm/p)·exp(−π·N(pm + t(b + √−3))/(2√3·p²)).

The even m give exactly Θ_K(2z/3) at the line λ = x + ω with λ/λ̄ ≡ u, as h/b ≡ (2x − 1)/3. With Odd(u) the odd m,
the class identity is then the same as, for each class,

    Σ_{t³=1} Odd(ut) = Σ_{t³=1} conj[Θ_K(2z/3)/√3 + (1 + 1/√3)·Θ_K(z/3)/2], z at the line with λ̄/λ ≡ ut,

which the script checks too. Single u fail.

Controls: θ_φ̄ for θ_φ in (19); u = λ/λ̄ for λ̄/λ in the class identity; single u for the classes in the odd part.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/ringclass.py [--lmax 62] [--hmax 38] [--cmax 200]
       [--pmax 110]
"""

import argparse
import cmath
import math

import cypari2

import numpy as np

from common import isprime
from hexagon import omega_mod, prime_over

S3 = math.sqrt(3)
W = complex(-0.5, S3 / 2)
C9 = math.sqrt(9 + 6 * S3)


def base(p):
    """b odd with b² ≡ −3 mod 4p², and ω mod q"""
    r = next(r for r in range(p) if (r * r + 3) % p == 0)
    r = (r - (r * r + 3) * pow(2 * r, -1, p * p)) % (p * p)
    b = r if r % 2 else r + p * p
    return b, omega_mod(prime_over(p, b), p)


def theta_k(z):
    """Θ_K(z) = Σ e((m² + mn + n²)z)"""
    n = int(math.sqrt(60 / (2 * math.pi * z.imag))) + 3
    x = np.arange(-n, n + 1)
    X, Y = np.meshgrid(x, x)
    return complex(np.sum(np.exp(2j * np.pi * z * (X * X + X * Y + Y * Y))))


def g_k(z):
    """G(z) = Θ_K(2z/3) + Θ_K(z/3)/2"""
    return theta_k(2 * z / 3) + theta_k(z / 3) / 2


def eis(p):
    """E(𝔟_λ) for each line, keyed by λ̄/λ mod q"""
    _, w = base(p)
    g = g_k
    out = {1: math.pi / (3 * S3) * g(p * (W - 1)).conjugate()}
    for x in range(3 * p):
        if x % 3 == 2 and (x * x - x + 1) % p:
            out[(x + w * w) * pow(x + w, -1, p) % p] = math.pi / (3 * S3 * p) * g((x + W) / p).conjugate()
    assert len(out) == p - 1
    return out


def partial(p, half=False):
    """θ_r(τ) = Σ_{k ≡ r mod p} e(k²τ), r mod p, at τ or τ + ½"""
    b, _ = base(p)
    k = np.arange(-6 * p, 6 * p + 1)
    t = np.exp(1j * np.pi * (k * k % (2 * p * p)) * b / (p * p) - np.pi * S3 * k.astype(float) ** 2 / (p * p))
    t = t * (-1.0) ** (k * half)
    return np.array([np.sum(t[k % p == r]) for r in range(p)])


def characters(p):
    """the nontrivial characters of (Z/p)* trivial on the cube roots of unity, as arrays over r mod p"""
    fac = [f for f in range(2, p) if (p - 1) % f == 0 and all(f % d for d in range(2, f))]
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // f, p) != 1 for f in fac))
    ind = {pow(g, j, p): j for j in range(p - 1)}
    out = []
    for j in range(3, p - 1, 3):
        ch = np.zeros(p, complex)
        for r in range(1, p):
            ch[r] = cmath.exp(2j * math.pi * j * ind[r] / (p - 1))
        out.append(ch)
    return out


def coefficients(p, ch, top, twist):
    """a_n of L(E ⊗ φ) for n ≤ top, times (−2/n) if twist"""
    _, w = base(p)
    a = np.zeros(top + 1)
    lim = math.isqrt(4 * top // 3) + 2
    for x in range(-lim, lim + 1, 2):
        x += 1 - x % 2
        for y in range(-lim - lim % 2, lim + 1, 2):
            n = x * x - x * y + y * y
            if 0 < n <= top and n % 3 and n % p and (x + y) % 3 == 1:
                u = (x + y * w * w) * pow(x + y * w, -1, p) % p
                v = (complex(x - y / 2, y * S3 / 2) * ch[u]).real
                a[n] += v * (1 if n % 8 in (1, 3) else -1) if twist else v
    return a


def law19(pari, top, twist):
    """(19) against PARI; at τ, also the Hecke step Σ_λ φ(λ̄/λ)·E(𝔟_λ) = L(E ⊗ φ, 1)"""
    c = dict(n=0, ok=0, ctl=0, cplx=0, odd=0, feq=-99, hecke=0)
    for p in (p for p in range(7, top, 6) if isprime(p)):
        t = partial(p, half=twist)
        e = None if twist else eis(p)
        level = (576 if twist else 36) * p * p
        na = int(20 * math.sqrt(level))
        for ch in characters(p):
            a = coefficients(p, ch, na, twist)
            ld = pari.lfuncreate([pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]"), 0, [0, 1], 2, level,
                                  1 if ch[p - 1].real > 0 else -1])
            c["feq"] = max(c["feq"], float(pari.lfuncheckfeq(ld)))
            lv = float(pari.real(pari.lfun(ld, 1)))
            k = math.pi / ((12 ** 0.25 if twist else C9) * p)
            th = k * abs(np.sum(ch * t)) ** 2
            thc = k * abs(np.sum(ch.conjugate() * t)) ** 2
            c["n"] += 1
            c["odd"] += ch[p - 1].real < 0
            c["ok"] += abs(lv - th) < 1e-9 * max(1, lv)
            if ch[p - 1].real > 0 and np.abs(ch.imag).max() > 1e-9:
                c["cplx"] += 1
                c["ctl"] += abs(lv - thc) < 1e-9 * max(1, lv)
            if e:
                c["hecke"] += abs(sum(ch[u] * v for u, v in e.items()) - lv) < 1e-9 * max(1, lv)
    return c


def classes(top):
    c = dict(p=0, n=0, ok=0, ctl=0)
    for p in (p for p in range(7, top, 6) if isprime(p)):
        _, w = base(p)
        e = eis(p)
        t = partial(p)
        T = {u: np.sum(t[u * np.arange(p) % p] * t.conjugate()) for u in range(1, p)}
        cube = [1, w, w * w % p]
        seen = set()
        c["p"] += 1
        for u in range(1, p):
            if u in seen:
                continue
            cos = [u * z % p for z in cube]
            seen.update(cos)
            lhs = p * C9 / math.pi * sum(e[v] for v in cos)
            c["n"] += 1
            c["ok"] += abs(lhs - sum(T[v] for v in cos)) < 1e-8 * abs(lhs)
            c["ctl"] += abs(lhs - sum(T[pow(v, -1, p)] for v in cos)) < 1e-8 * abs(lhs)
    return c


def poisson(top):
    """the even and odd parts of the Poisson form, at primes p ≡ 1 mod 3 below top"""
    c = dict(p=0, even=0, n=0, odd=0, cos=0, single=0)
    for p in (p for p in range(7, top, 6) if isprime(p)):
        b, w = base(p)
        t = partial(p)
        n = 6 * p
        Mp, T = np.meshgrid(np.arange(-n, n + 1), np.arange(-n, n + 1))
        M = Mp - (T * b) // p
        gauss = np.exp(-np.pi * ((p * M + T * b).astype(float) ** 2 + 3.0 * T.astype(float) ** 2) / (2 * S3 * p * p))
        z = {}
        for x in range(3 * p):
            if x % 3 == 2 and (x * x - x + 1) % p:
                z[(x + w * w) * pow(x + w, -1, p) % p] = (x + W) / p
        odd, pred = {}, {}
        c["p"] += 1
        for u in range(2, p):
            ph = np.exp(1j * np.pi * (2 * pow(1 - u, -1, p) - 1) * ((T * M) % (2 * p)) / p) * gauss
            whole = np.sum(t[u * np.arange(p) % p] * t.conjugate())
            even = np.sum(ph[M % 2 == 0])
            odd[u] = np.sum(ph[M % 2 == 1])
            pred[u] = (theta_k(2 * z[u] / 3) / S3 + (1 + 1 / S3) / 2 * theta_k(z[u] / 3)).conjugate()
            c["n"] += 1
            c["even"] += (abs(whole - (even + odd[u]) / math.sqrt(2 * S3)) < 1e-9 * abs(whole)
                          and abs(even - theta_k(2 * z[pow(u, -1, p)] / 3)) < 1e-9 * abs(even))
            c["single"] += abs(odd[u] - pred[u]) < 1e-9 * abs(pred[u])
        seen = {1, w, w * w % p}
        for u in range(2, p):
            if u not in seen:
                cos = [u * v % p for v in (1, w, w * w)]
                seen.update(cos)
                c["cos"] += 1
                c["odd"] += abs(sum(odd[v] - pred[v] for v in cos)) < 1e-9 * abs(sum(pred[v] for v in cos))
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lmax", type=int, default=62)
    ap.add_argument("--hmax", type=int, default=38)
    ap.add_argument("--cmax", type=int, default=200)
    ap.add_argument("--pmax", type=int, default=110)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(30)
    for twist, top in ((False, args.lmax), (True, args.hmax)):
        c = law19(pari, top, twist)
        line = "E⁽⁻²⁾ ⊗ φ at τ + ½" if twist else "E ⊗ φ at τ"
        print(f"(19) {line}, primes p ≡ 1 mod 3 below {top}: {c['ok']} of {c['n']} characters ({c['odd']} odd, both "
              f"sides 0), with θ_φ̄ (control) at {c['ctl']} of the {c['cplx']} even φ ≠ φ̄; worst functional "
              f"equation 1e{c['feq']:.0f}"
              + ("" if twist else f"; Hecke step Σ_λ φ(λ̄/λ)·E(𝔟_λ) = L(E ⊗ φ, 1) at {c['hecke']}"))
    k = classes(args.cmax)
    print(f"(19) class identity at {k['ok']} of the {k['n']} classes of the {k['p']} primes p ≡ 1 mod 3 below "
          f"{args.cmax}, with u = λ/λ̄ (control) at {k['ctl']}")
    c = poisson(args.pmax)
    print(f"(19) Poisson form and its even part at {c['even']} of the {c['n']} u ≠ 1 of the {c['p']} primes below "
          f"{args.pmax}; the odd part at {c['odd']} of {c['cos']} classes, at single u (control) {c['single']}")


if __name__ == "__main__":
    main()
