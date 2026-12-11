"""Law 19: ring class twists of y² = x³ + 1 and y² = x³ − 8, and its proof, step by step.

    (19) L(E ⊗ φ, 1) = π·|θ_φ(τ)|²/(c·p),  c = √(9 + 6√3) if φ(w) = 1,  c = √(6√3 − 9) if φ(w) = ω
         θ_r(τ) + ω²·θ_{wr}(τ) + ω·θ_{w²r}(τ) = 0, so θ_φ(τ) = 0 if φ(w) = ω²
         L(E⁽⁻²⁾ ⊗ φ, 1) = π·|θ_φ(τ + ½)|²/(12^(1/4)·p)

Here p ≡ 1 mod 3 is prime, b odd with b² ≡ −3 mod 4p², τ = (b + √−3)/(2p²), q the prime of Z[ω] of norm p with
q² | (b − √−3)/2, w ≡ ω mod q, φ a nontrivial character of (Z/p)*, θ_r(τ) = Σ_{k ≡ r mod p} e(k²τ) and
θ_φ = Σ_r φ(r)·θ_r. E: y² = x³ + 1, E⁽⁻²⁾: y² = x³ − 8. L(E ⊗ φ, s) = Σ β·φ(β̄/β mod q)·Nβ^(−s) over β ≡ 1 mod 2√−3
prime to p; E⁽⁻²⁾ ⊗ φ multiplies each term by (−2/Nβ). For φ = (·/p), p ≡ 1 mod 12, these are (9) and (10).

The proof, with u = λ̄/λ mod q over the p − 1 lines λ of Z[ω]/p other than q and q̄, 𝔟_λ = Zλ + pZ[ω], and
T_u = Σ_{k ≡ ul} e(k²τ − l²τ̄), T'_u the same at τ + ½, so that |θ_φ|² = Σ_u φ(u)·T_u:

    Hecke    L(E ⊗ φ, 1) = Σ_λ φ(u)·E(𝔟_λ), L(E⁽⁻²⁾ ⊗ φ, 1) = Σ_λ φ(u)·E'(𝔟_λ), with E(𝔟) = Σ_{β ∈ 𝔟, β ≡ 1} 1/β̄
             and E'(𝔟) = Σ_{β ∈ 𝔟, β ≡ 1} (−2/Nβ)/β̄, β ≡ 1 mod 2√−3, by Hecke's limit.
    split    E_m(𝔟) = Σ_{β ≡ ζ} ζ̄^m/β̄ over cube roots ζ; E = (E_0 + E_1 + E_2)/3 and E_m(ε𝔟) = ε^(1−m)·E_m(𝔟).
    expand   with z = (x + ω)/p for λ = x + ω (x ≡ 2 mod 3), η = (−1)^x·i, ν = p; z = p(ω − 1), η = −i, ν = 1 for λ = 1;
             a = conj Θ_K(2z/3), α = conj A(z/6), a' = conj[Θ_K(8z/3) − A(2z/3)], α' = conj A_χ(z/6), where
             Θ_K(z) = Σ e((m² + mn + n²)z), A sums over the γ ≡ 1 mod 2 only, and A_χ weights them by (−1/Nγ):
                 (2√3·ν/π)·E_1 = a + √3·ηα,  (2√3·ν/π)·E_2 = a − √3·ηα,  (2√3·ν/π)·E' = a' + (−1/p)·ηα'
    Poisson  √(2√3)·T_u = (p/ν)·(a + ηα),  √(2√3)·T'_u = (p/ν)·(a' + (−1/p)·ηα')
    so       √(2√3)·T_u = (p/π)·[(√3 + 1)·E_1 + (√3 − 1)·E_2],  T'_u = 12^(1/4)·(p/π)·E'(𝔟_λ), at every line.

Summing against φ gives (19): E_m sums to 0 over each class unless φ(w) matches its ε^(1−m).

At φ(w) = ω², χ'(β) = β·φ(β̄/β mod q)·(±1 for β ≡ ±1 mod √−3) is a Hecke character of conductor 𝔣 = √−3·p, and
L(E ⊗ φ, s) = (1 + 2·4^(−s))·L(χ', s). Hecke's sign is W = i·τ(ε)/√N𝔣 with τ(ε) = Σ_{x mod 𝔣} ε(x)·e(Tr(x/γ)),
γ = −3p; by the Chinese remainder theorem τ(ε) = i√3·g(φ)·g(φ̄) = i√3·φ(−1)·p, so W = −φ(−1) and L(E ⊗ φ, 1) = 0
for even φ. At the other φ, 𝔣 = 2√−3·p and W = φ(−1).

Controls: θ_φ̄ for θ_φ against PARI; −η for η in the expansions and Poisson sums; 1/u for u in the per-line
identities; ω and ω² swapped in the three-term relation.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/ringclass.py [--lmax 62] [--hmax 38] [--smax 80]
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
C6 = math.sqrt(6 * S3 - 9)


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
    """the nontrivial characters of (Z/p)*, as arrays over r mod p"""
    fac = [f for f in range(2, p) if (p - 1) % f == 0 and all(f % d for d in range(2, f))]
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // f, p) != 1 for f in fac))
    ind = {pow(g, j, p): j for j in range(p - 1)}
    out = []
    for j in range(1, p - 1):
        ch = np.zeros(p, complex)
        for r in range(1, p):
            ch[r] = cmath.exp(2j * math.pi * j * ind[r] / (p - 1))
        out.append(ch)
    return out


def kind(c):
    """m with c = ω^m"""
    return min(range(3), key=lambda m: abs(c - cmath.exp(2j * math.pi * m / 3)))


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


def primitive(p, ch, top):
    """a_n of the primitive L(χ', s), χ'(β) = β·φ(β̄/β mod q)·(±1 for β ≡ ±1 mod √−3), for φ(w) = ω²"""
    _, w = base(p)
    a = np.zeros(top + 1)
    lim = math.isqrt(4 * top // 3) + 2
    for x in range(-lim, lim + 1):
        for y in range(-lim, lim + 1):
            n = x * x - x * y + y * y
            if 0 < n <= top and n % p and (x + y) % 3:
                u = (x + y * w * w) * pow(x + y * w, -1, p) % p
                a[n] += (complex(x - y / 2, y * S3 / 2) * ch[u]).real * (1 if (x + y) % 3 == 1 else -1) / 6
    return a


def sign(p, ch, kd):
    """i·τ(ε)/√N𝔣, τ(ε) = Σ_{x mod 𝔣} ε(x)·e(Tr(x/γ)), 𝔣 = √−3·p or 2√−3·p, 𝔣𝔡 = (γ), γ = −3p or −6p"""
    _, w = base(p)
    g = 3 * p if kd == 2 else 6 * p
    a, b = (v.ravel() for v in np.meshgrid(np.arange(g), np.arange(g)))
    s, t = (a + b * w) % p, (a + b * w * w) % p
    ok = (s > 0) & (t > 0) & ((a + b) % 3 > 0) & ((a % 2 + b % 2 > 0) | (kd == 2))
    a, b, s, t = a[ok], b[ok], s[ok], t[ok]
    eps = ch[t * np.array([0] + [pow(v, -1, p) for v in range(1, p)])[s] % p]
    if kd == 2:
        eps = eps * np.where((a + b) % 3 == 1, 1, -1)
    else:
        unit = np.zeros((2, 2, 3), complex)                 # ζ̄·φ(ζ/ζ̄) at the unit ζ ≡ x mod 2√−3
        for za, zb in ((1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)):
            zeta = complex(za - zb / 2, zb * S3 / 2)
            unit[za % 2, zb % 2, (za + zb) % 3] = zeta.conjugate() * ch[(za + zb * w) * pow(za + zb * w * w, -1, p) % p]
        eps = eps * unit[a % 2, b % 2, (a + b) % 3]
    tau = np.sum(eps * np.exp(-2j * np.pi * (2 * a - b) / g)) / 3
    return 1j * tau / math.sqrt((3 if kd == 2 else 12) * p * p)


def law19(pari, top, twist):
    """(19) against PARI, with the Hecke step"""
    c = dict(n=0, ok=0, ctl=0, cplx=0, odd=0, feq=-99, hecke=0, zero=0, nz=0, kinds=[0, 0, 0], ev=[0, 0], od=[0, 0],
             w2=0, sg=0, sg_n=0, wrong=0)
    for p in (p for p in range(7, top, 6) if isprime(p)):
        _, w = base(p)
        t = partial(p, half=twist)
        e = eis_twist(p) if twist else eis(p)
        level = (576 if twist else 36) * p * p
        na = int(20 * math.sqrt(level))
        for ch in characters(p):
            kd = kind(ch[w])
            par = 1 if ch[p - 1].real > 0 else -1
            if not twist:
                sg = sign(p, ch, kd)
                c["sg_n"] += 1
                c["sg"] += abs(sg - (-par if kd == 2 else par)) < 1e-9
            if not twist and kd == 2:
                c["nz"] += 1
                c["zero"] += abs(np.sum(ch * t)) < 1e-9 * np.abs(t).max()
                a = primitive(p, ch, int(60 * 3 * p))
                ld = pari.lfuncreate([pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]"), 0, [0, 1], 2,
                                      9 * p * p, -par])
                c["feq"] = max(c["feq"], float(pari.lfuncheckfeq(ld)))
                c["wrong"] += float(pari.lfuncheckfeq(pari.lfuncreate([ld[0], 0, [0, 1], 2, 9 * p * p, par]))) < -9
                lv = 1.5 * float(pari.real(pari.lfun(ld, 1)))
                hk = sum(ch[u] * v for u, v in e.items())
                c["w2"] += abs(hk - lv) < 1e-9 * max(1, lv)
                if par > 0:
                    c["ev"][0] += 1
                    c["ev"][1] += abs(hk) < 1e-9
                else:
                    c["od"][0] += 1
                    c["od"][1] += abs(hk) > 1e-9
                continue
            c["kinds"][kd] += 1
            a = coefficients(p, ch, na, twist)
            ld = pari.lfuncreate([pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]"), 0, [0, 1], 2, level, par])
            c["feq"] = max(c["feq"], float(pari.lfuncheckfeq(ld)))
            lv = float(pari.real(pari.lfun(ld, 1)))
            k = math.pi / ((12 ** 0.25 if twist else C9 if kd == 0 else C6) * p)
            th = k * abs(np.sum(ch * t)) ** 2
            thc = k * abs(np.sum(ch.conjugate() * t)) ** 2
            c["n"] += 1
            c["odd"] += ch[p - 1].real < 0
            c["ok"] += abs(lv - th) < 1e-9 * max(1, lv)
            if ch[p - 1].real > 0 and np.abs(ch.imag).max() > 1e-9:
                c["cplx"] += 1
                c["ctl"] += abs(lv - thc) < 1e-9 * max(1, lv)
            c["hecke"] += abs(sum(ch[u] * v for u, v in e.items()) - lv) < 1e-9 * max(1, lv)
    return c


def odd_k(z, chi=False):
    """A(z) = Σ_{γ ≡ 1 mod 2} e(Nγ·z), or A_χ(z) with weights (−1/Nγ)"""
    n = int(math.sqrt(60 / (2 * math.pi * z.imag))) + 3
    X, Y = np.meshgrid(np.arange(-n - 1, n + 1, 2), np.arange(-n - 1, n + 1, 2) + 1)
    N = X * X + X * Y + Y * Y
    return complex(np.sum((np.where(N % 4 == 1, 1, -1) if chi else 1) * np.exp(2j * np.pi * z * N)))


def hecke(c, N, z):
    """Σ_{j,k} c[j mod N, k mod N]/(j + kz), Hecke-regularized, from its Fourier expansion"""
    tot = sum(c[a, 0] * math.pi / N / math.tan(math.pi * a / N) for a in range(1, N))
    tot -= sum(1j * math.pi / N * (1 - 2 * a / N) * c[:, a].sum() for a in range(1, N))
    ph = np.exp(2j * np.pi * np.outer(np.arange(N), np.arange(N)) / N)
    tab = np.array([[ph[n] @ c[:, k] - ph[n].conjugate() @ c[:, -k % N] for n in range(N)] for k in range(N)])
    top = int(40 * N / (2 * math.pi * z.imag)) + 1
    for k in range(1, top + 1):
        n = np.arange(1, top // k + 1)
        tot -= 2j * math.pi / N * np.sum(tab[k % N, n % N] * np.exp(2j * np.pi * n * k * z / N))
    return complex(tot)


def lines(p):
    """(u, x, z, η, ν) for each line, x None for λ = 1"""
    _, w = base(p)
    yield 1, None, p * (W - 1), -1j, 1
    for x in range(3 * p):
        if x % 3 == 2 and (x * x - x + 1) % p:
            yield (x + w * w) * pow(x + w, -1, p) % p, x, (x + W) / p, (-1) ** x * 1j, p


def eis_twist(p):
    """E'(𝔟_λ) for each line, keyed by λ̄/λ mod q, by Hecke's expansion"""
    out = {}
    for u, x, z, _, s in lines(p):
        c = np.zeros((24, 24))
        for j in range(24):
            for k in range(24):
                re, im = (j - k * p, k * p) if x is None else (p * j + k * x, k)
                if re % 2 and im % 2 == 0 and (re + im) % 3 == 1:
                    c[j, k] = 1 if (re * re - re * im + im * im) % 8 in (1, 3) else -1
        out[u] = hecke(c, 24, z).conjugate() / s
    return out


def steps(top):
    """the expansions, the Poisson sums, the per-line identities and the three-term relation"""
    c = dict(p=0, n=0, r=0, exp=0, exp_ctl=0, poi=0, poi_ctl=0, line=0, line_ctl=0, rel=0, rel_ctl=0)
    om = cmath.exp(2j * math.pi / 3)
    for p in (p for p in range(7, top, 6) if isprime(p)):
        _, w = base(p)
        e, e2 = eis(p), eis_twist(p)
        t, t2 = partial(p), partial(p, half=True)
        chi = 1 if p % 4 == 1 else -1
        c["p"] += 1
        for u, x, z, eps, s in lines(p):
            E1 = sum(e[u * pow(w, j, p) % p] for j in range(3))
            E2 = sum(om ** j * e[u * pow(w, j, p) % p] for j in range(3))
            a, al = theta_k(2 * z / 3).conjugate(), odd_k(z / 6).conjugate()
            a2 = (theta_k(8 * z / 3) - odd_k(2 * z / 3)).conjugate()
            al2 = odd_k(z / 6, chi=True).conjugate()
            T = np.sum(t[u * np.arange(p) % p] * t.conjugate())
            T2 = np.sum(t2[u * np.arange(p) % p] * t2.conjugate())
            Ti = np.sum(t[pow(u, -1, p) * np.arange(p) % p] * t.conjugate())
            T2i = np.sum(t2[pow(u, -1, p) * np.arange(p) % p] * t2.conjugate())
            k = 2 * S3 * s / math.pi
            r2 = math.sqrt(2 * S3)

            def close(x, y):
                return abs(x - y) < 1e-8 * max(abs(x), abs(y), 1)

            def expand(f):
                return close(k * E1, a + S3 * f * al) and close(k * E2, a - S3 * f * al) and close(
                    k * e2[u], a2 + chi * f * al2)

            def poisson(f):
                return close(r2 * T, p / s * (a + f * al)) and close(r2 * T2, p / s * (a2 + chi * f * al2))

            c["n"] += 1
            c["exp"] += expand(eps)
            c["exp_ctl"] += expand(-eps)
            c["poi"] += poisson(eps)
            c["poi_ctl"] += poisson(-eps)
            c["line"] += close(r2 * T, p / math.pi * ((S3 + 1) * E1 + (S3 - 1) * E2)) and close(
                T2, 12 ** 0.25 * p / math.pi * e2[u])
            c["line_ctl"] += close(r2 * Ti, p / math.pi * ((S3 + 1) * E1 + (S3 - 1) * E2)) and close(
                T2i, 12 ** 0.25 * p / math.pi * e2[u])
        for r in range(1, p):
            c["r"] += 1
            c["rel"] += abs(t[r] + om * om * t[w * r % p] + om * t[w * w * r % p]) < 1e-9 * abs(t[r])
            c["rel_ctl"] += abs(t[r] + om * t[w * r % p] + om * om * t[w * w * r % p]) < 1e-9 * abs(t[r])
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lmax", type=int, default=62)
    ap.add_argument("--hmax", type=int, default=38)
    ap.add_argument("--smax", type=int, default=80)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(30)
    for twist, top in ((False, args.lmax), (True, args.hmax)):
        c = law19(pari, top, twist)
        if twist:
            line = "E⁽⁻²⁾ ⊗ φ at τ + ½"
        else:
            line = f"E ⊗ φ at τ, φ(w) = 1 at {c['kinds'][0]} and φ(w) = ω at {c['kinds'][1]}"
        print(f"(19) {line}, primes p ≡ 1 mod 3 below {top}: {c['ok']} of {c['n']} characters ({c['odd']} odd, both "
              f"sides 0), with θ_φ̄ (control) at {c['ctl']} of the {c['cplx']} even φ ≠ φ̄; worst functional "
              f"equation 1e{c['feq']:.0f}; Hecke step at {c['hecke']}"
              + ("" if twist else f"; at the {c['nz']} φ with φ(w) = ω²: θ_φ(τ) = 0 at {c['zero']}, Hecke step "
                 f"= 3/2·L(χ', 1) at {c['w2']}, with L = 0 at {c['ev'][1]} of the {c['ev'][0]} even φ and ≠ 0 at "
                 f"{c['od'][1]} of the {c['od'][0]} odd φ, and sign +φ(−1) (control) passing the functional "
                 f"equation at {c['wrong']}; i·τ(ε)/√N𝔣 = the sign φ(−1), or −φ(−1) if φ(w) = ω², at "
                 f"{c['sg']} of {c['sg_n']}"))
    c = steps(args.smax)
    print(f"(19) proof steps at the {c['n']} lines of the {c['p']} primes p ≡ 1 mod 3 below {args.smax}: expansions "
          f"at {c['exp']}, with −η (control) at {c['exp_ctl']}; Poisson sums at {c['poi']}, with −η (control) at "
          f"{c['poi_ctl']}; per-line identities at {c['line']}, with 1/u (control) at {c['line_ctl']}; three-term "
          f"relation at {c['rel']} of {c['r']} r, with ω and ω² swapped (control) at {c['rel_ctl']}")


if __name__ == "__main__":
    main()
