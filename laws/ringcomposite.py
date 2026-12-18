"""Law 19 at squarefree n, and its fourth line, step by step and against PARI.

Let n be squarefree with every prime ≡ 1 mod 3, b odd with b² ≡ −3 mod 4n², τ = (b + √−3)/(2n²), q = ∏ q_p with
q_p the prime over p with q_p² | (b − √−3)/2, w ≡ ω mod q, and φ a character of (Z/n)* nontrivial at each prime
of n. θ_φ(τ) = Σ_k φ(k)·e(k²τ) and ϑ_φ(z) = Σ_k (−4/k)·φ(k)·e(k²z). Then

    (19) at n  L(E ⊗ φ, 1) = π·|θ_φ(τ)|²/(c·n),  c = √(9 + 6√3) if φ(w) = 1,  c = √(6√3 − 9) if φ(w) = ω
               θ_φ(τ) = 0 if φ(w) = ω²
               L(E⁽⁻²⁾ ⊗ φ, 1) = π·|θ_φ(τ + ½)|²/(12^(1/4)·n)
    fourth     L(E⁽²⁾ ⊗ φ, 1) = π·|ϑ_φ(τ/4)|²/(12^(1/4)·n)

E⁽²⁾ is y² = x³ + 8, and E⁽²⁾ ⊗ φ multiplies each term β·φ(β̄/β mod q)·Nβ^(−s) of L(E ⊗ φ, s) by (2/Nβ), as
E⁽⁻²⁾ ⊗ φ does by (−2/Nβ). For φ = (·/n) the first, third and fourth lines are Z₁, Z₂ and Z₃ of twists-28.md:
L(E⁽ⁿ⁾, 1) and L(E⁽⁻²ⁿ⁾, 1) at n ≡ 1 mod 4, and L(E⁽⁻²ⁿ⁾, 1) at n ≡ 3 mod 4.

The proof is that of (19) in ringclass.py. The line of u ∈ (Z/n)* has m = ∏_{p ∤ u − 1} p, n' = n/m, x ≡ 2 mod 3
with x ≡ (uw − w²)/(1 − u) mod m, 𝔟 = mZ + n'(x + ω)Z, z = n'(x + ω)/m, η = (−1)^x·i and ν = m. With
T''_u = Σ_{k ≡ ul, k, l odd} (−4/k)(−4/l)·e((k²τ − l²τ̄)/4) and E''(𝔟) = Σ (2/Nβ)/β̄:

    expand   (2√3·ν/π)·E'' = a' − (−1/n)·ηα', and the expansions of ringclass.py with n for p
    Poisson  √(2√3)·T_u = (n/m)·(a + ηα), √(2√3)·T'_u = (n/m)·(a' + (−1/n)·ηα'), √(2√3)·T''_u = (n/m)·(a' − (−1/n)·ηα')
    so       the per-line identities of ringclass.py with n for p, and T''_u = 12^(1/4)·(n/π)·E''(𝔟)

E(𝔟) is computed by Hecke's expansion in a reduced basis of 𝔟.

Checks: each step at every line, the mixed lines 1 < m < n included; each line of the law against PARI at every φ
of the primes below --pmax and of n = 91; Z₁, Z₂, Z₃ against L(1) of the twisted curves.

Controls: −η for η in the expansions and Poisson sums; the sign of E' for that of E'' in the fourth line's
expansion and Poisson sum; 1/u for u in the per-line identities; θ_φ̄ for θ_φ against PARI; L(E⁽²ⁿ⁾, 1) for
L(E⁽⁻²ⁿ⁾, 1) in Z₃.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/ringcomposite.py [--pmax 38]
"""

import argparse
import cmath
import itertools
import math

import cypari2

import numpy as np

from common import isprime, jacobi
from hexagon import omega_mod, prime_over
from hexcomposite import crt
from ringclass import hecke, odd_k, theta_k

S3 = math.sqrt(3)
W = complex(-0.5, S3 / 2)
C9 = math.sqrt(9 + 6 * S3)
C6 = math.sqrt(6 * S3 - 9)
Q4 = 12 ** 0.25
R2 = math.sqrt(2 * S3)
STEPS = ([7], [13], [19], [31], [7, 13], [7, 19], [7, 31], [13, 19], [13, 31], [13, 37], [7, 13, 19], [7, 19, 31])


def base(ps):
    """n, b odd with b² ≡ −3 mod 4n², and w ≡ ω mod q"""
    n = math.prod(ps)
    rs = []
    for p in ps:
        r = next(r for r in range(p) if (r * r + 3) % p == 0)
        rs.append((r - (r * r + 3) * pow(2 * r, -1, p * p)) % (p * p))
    r = crt(rs, [p * p for p in ps])
    b = r if r % 2 else r + n * n
    assert (b * b + 3) % (4 * n * n) == 0
    return n, b, crt([omega_mod(prime_over(p, b), p) for p in ps], ps)


def partial(n, b, mode):
    """θ_r(τ), θ_r(τ + ½), or ϑ_r(τ/4) = Σ_{k ≡ r, k odd} (−4/k)·e(k²τ/4), over r mod n"""
    four = mode == "4"
    k = np.arange(-12 * n - 1, 12 * n + 2, 2) if four else np.arange(-6 * n, 6 * n + 1)
    m = (8 if four else 2) * n * n
    ph = (k * k % m) * (b % m) % m
    t = np.exp(2j * np.pi * ph / m - np.pi * S3 * k.astype(float) ** 2 / (m / 2))
    if four:
        t = t * np.where(k % 4 == 1, 1, -1)
    if mode == "half":
        t = t * (-1.0) ** k
    out = np.zeros(n, complex)
    np.add.at(out, k % n, t)
    return out


def line(ps, n, w, u):
    """m, n', x, z, η of the line with λ̄/λ ≡ u"""
    m = math.prod(p for p in ps if (u - 1) % p)
    x = crt([(u * w - w * w) * pow(1 - u, -1, m) % m, 2], [m, 3]) if m > 1 else 2
    return m, n // m, x, n // m * (x + W) / m, (-1) ** x * 1j


def nrm(v):
    return v[0] * v[0] - v[0] * v[1] + v[1] * v[1]


def cx(v):
    return v[0] + v[1] * W


def reduced(m, n1, x):
    """a reduced basis (v1, v2) of mZ + n'(x + ω)Z in Z[ω] coordinates, Im(v2/v1) > 0, by exact Gauss reduction"""
    return reduce_pair((m, 0), (n1 * x, n1))


def reduce_pair(v1, v2):
    """a reduced basis of v1·Z + v2·Z in Z[ω] coordinates, Im(v2/v1) > 0, by exact Gauss reduction"""
    while True:
        if nrm(v2) < nrm(v1):
            v1, v2 = v2, v1
        # 2·Re(v2·v̄1), with v2·v̄1 = p + qω
        p = v2[0] * (v1[0] - v1[1]) + v2[1] * v1[1]
        q = v2[1] * v1[0] - v2[0] * v1[1]
        t = (2 * p - q + nrm(v1)) // (2 * nrm(v1))
        if t == 0:
            break
        v2 = (v2[0] - t * v1[0], v2[1] - t * v1[1])
    if v2[1] * v1[0] - v2[0] * v1[1] < 0:
        v2 = (-v2[0], -v2[1])
    return v1, v2


def weight(N, sym):
    """(sym/N) for sym = 1, −2, 2, and (−4/N) for sym = −1, at odd N"""
    if sym == 1:
        return 1
    if sym == -1:
        return 1 if N % 4 == 1 else -1
    return 1 if N % 8 in ((1, 3) if sym == -2 else (1, 7)) else -1


def weights(N, sym):
    """weight(N, sym) over an array of odd N"""
    if sym == 1:
        return np.ones(len(N), dtype=np.int64)
    if sym == -1:
        return np.where(N % 4 == 1, 1, -1)
    return np.where(np.isin(N % 8, (1, 3) if sym == -2 else (1, 7)), 1, -1)


def eis(m, n1, x, sym):
    """Σ_{β ∈ 𝔟, β ≡ 1 mod 2√−3} (sym/Nβ)/β̄, Hecke-regularized, in a reduced basis of 𝔟"""
    v1, v2 = reduced(m, n1, x)
    c = np.zeros((24, 24))
    for j in range(24):
        for k in range(24):
            re, im = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            if re % 2 and im % 2 == 0 and (re + im) % 3 == 1:
                c[j, k] = weight(nrm((re, im)), sym)
    return hecke(c, 24, cx(v2) / cx(v1)).conjugate() / cx(v1).conjugate()


def lines(ps):
    """n, b, w, the partial sums, and per line u: (m, n', x, z, η) and E, E', E''"""
    n, b, w = base(ps)
    out = {}
    for u in (u for u in range(1, n) if math.gcd(u, n) == 1):
        m, n1, x, z, eta = line(ps, n, w, u)
        out[u] = (m, n1, x, z, eta, eis(m, n1, x, 1), eis(m, n1, x, -2), eis(m, n1, x, 2))
    return n, b, w, {md: partial(n, b, md) for md in ("1", "half", "4")}, out


def close(x, y):
    return abs(x - y) < 1e-8 * max(abs(x), abs(y), 1)


def steps(data):
    """the expansions, the Poisson sums and the per-line identities at every line"""
    n, b, w, th, ln = data
    c = dict(n=0, mixed=0, exp=0, exp_ctl=0, exp4_ctl=0, poi=0, poi_ctl=0, poi4_ctl=0, line=0, line_ctl=0)
    chi = 1 if n % 4 == 1 else -1
    om = cmath.exp(2j * math.pi / 3)
    idx = np.arange(n)
    for u, (m, n1, x, z, eta, e, e2, e4) in ln.items():
        E1 = sum(ln[u * pow(w, j, n) % n][5] for j in range(3))
        E2 = sum(om ** j * ln[u * pow(w, j, n) % n][5] for j in range(3))
        a, al = theta_k(2 * z / 3).conjugate(), odd_k(z / 6).conjugate()
        a2 = (theta_k(8 * z / 3) - odd_k(2 * z / 3)).conjugate()
        al2 = odd_k(z / 6, chi=True).conjugate()
        T, T2, T4 = (np.sum(th[md][u * idx % n] * th[md].conjugate()) for md in ("1", "half", "4"))
        Ti, T2i, T4i = (np.sum(th[md][pow(u, -1, n) * idx % n] * th[md].conjugate()) for md in ("1", "half", "4"))
        k = 2 * S3 * m / math.pi

        def expand(f, s4):
            return (close(k * E1, a + S3 * f * al) and close(k * E2, a - S3 * f * al)
                    and close(k * e2, a2 + chi * f * al2) and close(k * e4, a2 - s4 * chi * f * al2))

        def poisson(f, s4):
            return (close(R2 * T, n / m * (a + f * al)) and close(R2 * T2, n / m * (a2 + chi * f * al2))
                    and close(R2 * T4, n / m * (a2 - s4 * chi * f * al2)))

        def per_line(t, t2, t4):
            return (close(R2 * t, n / math.pi * ((S3 + 1) * E1 + (S3 - 1) * E2))
                    and close(t2, Q4 * n / math.pi * e2) and close(t4, Q4 * n / math.pi * e4))

        c["n"] += 1
        c["mixed"] += 1 < m < n
        c["exp"] += expand(eta, 1)
        c["exp_ctl"] += expand(-eta, 1)
        c["exp4_ctl"] += close(k * e4, a2 + chi * eta * al2)
        c["poi"] += poisson(eta, 1)
        c["poi_ctl"] += poisson(-eta, 1)
        c["poi4_ctl"] += close(R2 * T4, n / m * (a2 + chi * eta * al2))
        c["line"] += per_line(T, T2, T4)
        c["line_ctl"] += per_line(Ti, T2i, T4i)
    return c


def characters(ps):
    """the characters of (Z/n)* nontrivial at each p | n, as arrays over r mod n"""
    n = math.prod(ps)
    tabs = []
    for p in ps:
        g = next(g for g in range(2, p) if len({pow(g, j, p) for j in range(p - 1)}) == p - 1)
        ind = {pow(g, j, p): j for j in range(p - 1)}
        tabs.append(np.array([ind.get(r % p, -1) for r in range(n)]))
    for js in itertools.product(*(range(1, p - 1) for p in ps)):
        ch = np.ones(n, complex)
        for p, j, ind in zip(ps, js, tabs):
            ch = ch * np.where(ind >= 0, np.exp(2j * np.pi * j * ind / (p - 1)), 0)
        yield ch


def lattice(n, w, top):
    """β = x + yω ≡ 1 mod 2√−3 prime to n with Nβ ≤ top: Nβ, β and u = β̄/β mod q"""
    lim = math.isqrt(4 * top // 3) + 2
    X, Y = np.meshgrid(np.arange(-lim - 1, lim + 2), np.arange(-lim - 1, lim + 2))
    X, Y = X.ravel(), Y.ravel()
    N = X * X - X * Y + Y * Y
    ok = (X % 2 == 1) & (Y % 2 == 0) & ((X + Y) % 3 == 1) & (N <= top) & (np.gcd(N, n) == 1)
    X, Y, N = X[ok], Y[ok], N[ok]
    u = np.array([(x + y * w * w) * pow(int(x + y * w), -1, n) % n for x, y in zip(X, Y)])
    return N, X - Y / 2 + 1j * Y * S3 / 2, u


def lvalue(pari, ch, lat, sym, level, top):
    """L(E^(sym) ⊗ φ, 1) by PARI, with the root number ±φ(−1) that passes the functional equation"""
    N, beta, u = lat
    a = np.zeros(top + 1)
    wt = weights(N, sym)
    np.add.at(a, N, (beta * ch[u]).real * wt)
    vec = pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]")
    par = 1 if ch[-1].real > 0 else -1
    best = None
    for root in (par, -par):
        ld = pari.lfuncreate([vec, 0, [0, 1], 2, level, root])
        feq = float(pari.lfuncheckfeq(ld))
        if best is None or feq < best[0]:
            best = (feq, root, ld)
    return float(pari.real(pari.lfun(best[2], 1))), best[0], best[1] == par


def against_pari(pari, ps):
    """each line of the law at every φ nontrivial at each p | n"""
    data = lines(ps)
    n, b, w, th, ln = data
    c = dict(n=0, odd=0, kinds=[0, 0, 0], ok=[0, 0, 0], zero=[0, 0, 0], hecke=[0, 0, 0], w2=0, ctl=0, cplx=0,
             feq=-999, par=[0, 0, 0])
    tops = {1: int(20 * math.sqrt(36) * n), -2: int(20 * math.sqrt(576) * n), 2: int(20 * math.sqrt(576) * n)}
    lats = {s: lattice(n, w, t) for s, t in tops.items()}
    for ch in characters(ps):
        c["n"] += 1
        kd = min(range(3), key=lambda j: abs(ch[w] - cmath.exp(2j * math.pi * j / 3)))
        odd = ch[-1].real < 0
        for i, (sym, md) in enumerate(((1, "1"), (-2, "half"), (2, "4"))):
            if sym == 1 and kd == 2:
                c["w2"] += abs(np.sum(ch * th["1"])) < 1e-9 * np.abs(th["1"]).max()
                continue
            lv, feq, par = lvalue(pari, ch, lats[sym], sym, (36 if sym == 1 else 576) * n * n, tops[sym])
            c["feq"] = max(c["feq"], feq)
            c["par"][i] += par
            cst = (C9 if kd == 0 else C6) if sym == 1 else Q4
            val = math.pi * abs(np.sum(ch * th[md])) ** 2 / (cst * n)
            hk = sum(ch[u] * v[5 + i] for u, v in ln.items())
            c["ok"][i] += close(lv, val)
            c["zero"][i] += abs(lv) < 1e-9 and abs(val) < 1e-9
            c["hecke"][i] += close(hk, lv)
            if np.abs(ch.imag).max() > 1e-9 and abs(val) > 1e-9:
                c["cplx"] += 1
                c["ctl"] += close(lv, math.pi * abs(np.sum(ch.conjugate() * th[md])) ** 2 / (cst * n))
        c["kinds"][kd] += 1
        c["odd"] += odd
    return n, c, data


def curves(pari, data):
    """Z₁, Z₂ at n ≡ 1 mod 4 and Z₃ at n ≡ 3 mod 4, for φ = (·/n), against L(1) of the twisted curves"""
    n, b, w, th, ln = data
    phi = np.array([jacobi(r, n) for r in range(n)], float)

    def L(d):
        return float(pari.lfun(pari.ellinit([0, 0, 0, 0, d ** 3]), 1))

    def hk(i):
        return sum(phi[u] * v[5 + i] for u, v in ln.items()).real

    if n % 4 == 1:
        z1 = math.pi * abs(np.sum(phi * th["1"])) ** 2 / (C9 * n)
        z2 = math.pi * abs(np.sum(phi * th["half"])) ** 2 / (Q4 * n)
        l1, l2 = L(n), L(-2 * n)
        return dict(Z1=close(z1, l1) and close(hk(0), l1), Z2=close(z2, l2) and close(hk(1), l2), vals=(l1, l2))
    z3 = math.pi * abs(np.sum(phi * th["4"])) ** 2 / (Q4 * n)
    l3 = L(-2 * n)
    return dict(Z3=close(z3, l3) and close(hk(2), l3), ctl=close(z3, L(2 * n)), vals=(l3,))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=38)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(30)
    names = ("E ⊗ φ at τ", "E⁽⁻²⁾ ⊗ φ at τ + ½", "E⁽²⁾ ⊗ φ at τ/4, the fourth line")
    for ps in [[p] for p in range(7, args.pmax, 6) if isprime(p)] + [[7, 13]]:
        n, c, _ = against_pari(pari, ps)
        print(f"n = {n}: {c['n']} characters nontrivial at each prime ({c['odd']} odd), φ(w) = 1, ω, ω² at "
              f"{c['kinds'][0]}, {c['kinds'][1]}, {c['kinds'][2]}; θ_φ(τ) = 0 at {c['w2']} of the {c['kinds'][2]} "
              f"φ with φ(w) = ω²; worst functional equation 2^{c['feq']:.0f}; θ_φ̄ (control) at {c['ctl']} of "
              f"{c['cplx']}", flush=True)
        for i, nm in enumerate(names):
            k = c["n"] - (c["kinds"][2] if i == 0 else 0)
            print(f"    {nm}: law at {c['ok'][i]} of {k} ({c['zero'][i]} with both sides 0), Hecke step at "
                  f"{c['hecke'][i]}, root number φ(−1) at {c['par'][i]}", flush=True)
    for ps in STEPS:
        data = lines(ps)
        c = steps(data)
        z = curves(pari, data)
        n = data[0]
        zs = ", ".join(f"{k} {'holds' if v else 'fails'}" for k, v in z.items() if k[0] == "Z")
        vals = ", ".join(f"{v if abs(v) > 1e-10 else 0:.10f}" for v in z["vals"])
        ctl = f", with L(E⁽²ⁿ⁾, 1) (control) {'holding' if z['ctl'] else 'failing'}" if "ctl" in z else ""
        name = f"{n} = {'·'.join(map(str, ps))}" if len(ps) > 1 else str(n)
        print(f"n = {name}: {c['n']} lines ({c['mixed']} mixed); expansions at {c['exp']}, "
              f"with −η (control) at {c['exp_ctl']} and the sign of E' for E'' (control) at {c['exp4_ctl']}; "
              f"Poisson sums at {c['poi']}, with −η (control) at {c['poi_ctl']} and the sign of T' for T'' "
              f"(control) at {c['poi4_ctl']}; per-line identities at {c['line']}, with 1/u (control) at "
              f"{c['line_ctl']}; {zs} at L(1) = {vals}{ctl}", flush=True)


if __name__ == "__main__":
    main()
