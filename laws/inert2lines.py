"""Law (177), the L line over the five fields of class number 1 where 2 is inert, and each step of its proof.

Let d = 11, 19, 43, 67 or 163, K = Q(√−d), and E the curve of conductor d² with complex multiplication by O_K, whose
Hecke character is ψ(β) = ε(β)·β with ε((a + c√−d)/2) = (2a/d). Let n be odd and squarefree with every prime split
in K, b² ≡ −d mod 4n², τ = (b + √−d)/(16n²), q = ∏ q_p with √−d ≡ b mod q_p, and φ a character of (Z/n)* nontrivial
at each prime of n. With ϑ_φ(τ) = Σ_k (−4/k)·φ(k)·e(k²τ):

    L(E ⊗ φ, 1) = π·|ϑ_φ(τ)|²/(d^(1/4)·n)

L(E ⊗ φ, s) = ½ Σ_β ε(β)·φ(β̄/β mod q)·β·Nβ^(−s) over β prime to n. At even φ both sides vanish. At φ = (·/n) it is
L(E⁽ⁿ*⁾, 1), n* = (−1/n)·n.

The proof, with the line of u ∈ (Z/n)*: m = ∏_{p ∤ u − 1} p, n' = n/m, h odd with h ≡ (1 + u)/(1 − u) mod m,
x odd with d | x and x ≡ bh mod m, 𝔟 = mZ + n'(x + √−d)/2·Z, z = n'(x + √−d)/(2m), Θ(w) = Σ_{γ ∈ O_K} e(Nγ·w):

    Hecke    L = ½ Σ_u φ(u)·E(𝔟_u), E(𝔟) = Σ_{β ∈ 𝔟} ε(β)/β̄
    expand   (√d·m/(2π))·E(𝔟) = conj Θ(z/d)
    Poisson  T_u = (n/(m·d^(1/4)))·conj Θ(z/d), T_u = Σ_{k ≡ ul, k, l odd} (−4/k)(−4/l)·e(k²τ − l²τ̄)
    so       T_u = d^(1/4)·(n/(2π))·E(𝔟_u) at every line.

Checks: E against PARI's minimal twist of the curve with CM by O_K; each step at every line of several n per field,
mixed lines included; the line against PARI at every φ of one or two n per field; at φ = (·/n), against
L(E⁽ⁿ*⁾, 1) from PARI's twist of E.

Controls, counted at the lines where they predict a different value: x + 2m for x in the expansion; Θ for conj Θ in
the Poisson step; T_u without the weights (−4/k), over all k and l, in the Poisson step; ε = 1 in the line; ϑ_φ̄ for
ϑ_φ, and θ_φ(τ) = Σ_k φ(k)·e(k²τ) for ϑ_φ, against PARI.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/inert2lines.py
"""

import math

import cypari2
import numpy as np

from hexcomposite import crt
from ringclass import hecke
from sqrt2lines import characters, close
from sqrt7lines import lseries

J = {11: -32768, 19: -884736, 43: -884736000, 67: -147197952000, 163: -262537412640768000}
PS = {
    11: ([3], [5], [23], [31], [3, 5], [3, 23], [5, 23]),
    19: ([5], [7], [11], [17], [5, 7], [5, 11]),
    43: ([11], [13], [17], [11, 13]),
    67: ([17], [19], [23], [17, 19]),
    163: ([41], [43], [47], [41, 43]),
}
PARI_PS = {11: ([23], [3, 5], [3, 23]), 19: ([23], [5, 7]), 43: ([11], [13]), 67: ([17], [19]), 163: ([41],)}


def leg(a, d):
    a %= d
    return 0 if a == 0 else 1 if pow(a, (d - 1) // 2, d) == 1 else -1


def m4(k):
    return (0, 1, 0, -1)[k % 4]


def base(ps, d):
    """n and b with b² ≡ −d mod 4n², b odd"""
    n = math.prod(ps)
    rs = []
    for p in ps:
        r = next(r for r in range(p) if (r * r + d) % p == 0)
        rs.append((r - (r * r + d) * pow(2 * r, -1, p * p)) % (p * p))
    b = crt([crt(rs, [p * p for p in ps]), 1], [n * n, 2])
    assert (b * b + d) % (4 * n * n) == 0
    return n, b


def partial(n, b, d, weighted=True):
    """ϑ_r(τ) = Σ_{k ≡ r mod n} (−4/k)·e(k²τ) over r mod n, or θ_r(τ) with weight 1"""
    top = int(4 * n * math.sqrt(45 / (2 * math.pi * math.sqrt(d)))) + 4
    k = np.arange(-top, top + 1)
    w = np.array([m4(int(x)) for x in k], float) if weighted else np.ones(len(k))
    md = 16 * n * n
    ph = (k * k % md) * (b % md) % md
    t = w * np.exp(2j * np.pi * ph / md - 2 * np.pi * math.sqrt(d) * k.astype(float) ** 2 / md)
    out = np.zeros(n, complex)
    np.add.at(out, k % n, t)
    return out


def cx(v, d):
    return (v[0] + v[1] * 1j * math.sqrt(d)) / 2


def reduced(v1, v2, d):
    """a reduced basis of v1Z + v2Z, Im(v2/v1) > 0, by exact Gauss reduction; v = (a, c) is (a + c√−d)/2"""
    def dot(v, w):
        return v[0] * w[0] + d * v[1] * w[1]

    while True:
        if dot(v2, v2) < dot(v1, v1):
            v1, v2 = v2, v1
        t = (2 * dot(v2, v1) + dot(v1, v1)) // (2 * dot(v1, v1))
        if t == 0:
            break
        v2 = (v2[0] - t * v1[0], v2[1] - t * v1[1])
    if v2[1] * v1[0] - v2[0] * v1[1] < 0:
        v2 = (-v2[0], -v2[1])
    return v1, v2


def eis(v1, v2, d, wt):
    """Σ_{β ∈ v1Z + v2Z} w(β)/β̄, Hecke-regularized, in a reduced basis"""
    v1, v2 = reduced(v1, v2, d)
    c = np.array([[wt(j * v1[0] + k * v2[0]) for k in range(d)] for j in range(d)], float)
    return hecke(c, d, cx(v2, d) / cx(v1, d)).conjugate() / cx(v1, d).conjugate()


def big_theta(w, d):
    """Θ(w) = Σ_{a ≡ c mod 2} e((a² + dc²)/4·w), as Σ over the parity of products of two theta sums"""
    r = int(math.sqrt(4 * 45 / (2 * math.pi * w.imag))) + 3
    a = np.arange(-r, r + 1)
    sa = np.exp(2j * np.pi * w * a.astype(float) ** 2 / 4)
    sc = np.exp(2j * np.pi * w * d * a.astype(float) ** 2 / 4)
    return complex(sum(sa[a % 2 == s].sum() * sc[a % 2 == s].sum() for s in (0, 1)))


def line(ps, n, b, u, d, shift=0):
    """m, n', x and z of the line of u, x ≡ d mod 2d, or x + 2m·shift"""
    m = math.prod(p for p in ps if (u - 1) % p)
    x = crt([b * (1 + u) * pow(1 - u, -1, m) % m, d], [m, 2 * d]) if m > 1 else d
    x += 2 * m * shift
    return m, n // m, x, n // m * (x + 1j * math.sqrt(d)) / (2 * m)


def steps(ps, d):
    """the expansion, the Poisson sum and the per-line identity at every line"""
    n, b = base(ps, d)
    t = partial(n, b, d)
    plain = partial(n, b, d, False)
    idx = np.arange(n)
    c = dict(n=0, mixed=0, exp=0, poi=0, line=0)
    for key in ("exp", "poi", "plain", "line"):
        c[key + "_ctl"], c[key + "_lines"] = 0, 0

    def control(key, lhs, good, bad):
        """a control counts only where it predicts a different value"""
        if not close(good, bad):
            c[key + "_lines"] += 1
            c[key + "_ctl"] += close(lhs, bad)

    E = {}
    for u in (u for u in range(1, n) if math.gcd(u, n) == 1):
        m, n1, x, z = line(ps, n, b, u, d)
        e = eis((2 * m, 0), (n1 * x, n1), d, lambda a: leg(2 * a, d))
        e_ctl = eis((2 * m, 0), (n1 * x, n1), d, lambda a: 1)
        z_ctl = line(ps, n, b, u, d, 1)[3]
        g = big_theta(z / d, d)
        T = np.sum(t[u * idx % n] * t.conjugate())
        c["n"] += 1
        c["mixed"] += 1 < m < n
        lhs = math.sqrt(d) * m / (2 * math.pi) * e
        c["exp"] += close(lhs, g.conjugate())
        control("exp", lhs, g.conjugate(), big_theta(z_ctl / d, d).conjugate())
        k = n / (m * d ** 0.25)
        c["poi"] += close(T, k * g.conjugate())
        control("poi", T, k * g.conjugate(), k * g)
        pT = np.sum(plain[u * idx % n] * plain.conjugate())
        if not close(pT, T):
            c["plain_lines"] += 1
            c["plain_ctl"] += close(pT, k * g.conjugate())
        k = d ** 0.25 * n / (2 * math.pi)
        c["line"] += close(T, k * e)
        control("line", T, k * e, k * e_ctl)
        E[u] = e
    return n, b, c, t, plain, E


def lattice(n, b, d, top):
    """β = (a + c√−d)/2 prime to dn with Nβ ≤ top: Nβ, β, u = β̄/β mod q, a"""
    lim = math.isqrt(4 * top) + 2
    A, C = np.meshgrid(np.arange(-lim, lim + 1), np.arange(-(lim // 3) - 1, lim // 3 + 2))
    A, C = A.ravel(), C.ravel()
    ok = (A - C) % 2 == 0
    A, C = A[ok], C[ok]
    N = (A * A + d * C * C) // 4
    ok = (N > 0) & (N <= top) & (np.gcd(N, d * n) == 1)
    A, C, N = A[ok], C[ok], N[ok]
    s = b % n
    h = pow(2, -1, n)
    u = np.array([(a - c * s) * h % n * pow(int((a + c * s) * h % n), -1, n) % n for a, c in zip(A, C)])
    return N, cx((A, C), d), u, A


def curve(pari, d):
    """PARI's minimal twist of the curve with j = j(O_K), its conductor, and a_p against ψ at p < 500"""
    e0 = pari.ellinit(pari.ellfromj(J[d]))
    D = int(pari.ellminimaltwist(e0))
    e = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(e0, D)) if D != 1 else e0))
    agree = total = 0
    for p in (p for p in range(3, 500) if pari.isprime(p) and p != d):
        total += 1
        if leg(-d, p) != 1:
            agree += int(pari.ellap(e, p)) == 0
            continue
        a, c = next((a, c) for c in range(1, 2 * p) for a in range(1, 2 * p) if a * a + d * c * c == 4 * p)
        agree += int(pari.ellap(e, p)) == a * leg(2 * a, d)
    return e, [int(x) for x in e[:5]], int(pari.ellglobalred(e)[0]), agree, total


def against_pari(pari, ps, d):
    """the line at every φ nontrivial at each p | n, against PARI"""
    n = math.prod(ps)
    c = dict(n=0, odd=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, plain=0, plain_n=0, feq=-999)
    top = 40 * d * n
    _, b, _, t, plain, E = steps(ps, d)
    N, beta, u, A = lattice(n, b, d, top)
    wt = np.array([leg(2 * int(a), d) for a in A])
    for ch in characters(ps):
        c["n"] += 1
        c["odd"] += ch[-1].real < 0
        a = np.zeros(top + 1)
        np.add.at(a, N, (beta * ch[u]).real * wt / 2)
        lv, feq = lseries(pari, a, d * d * n * n)
        c["feq"] = max(c["feq"], feq)
        val = math.pi * abs(np.sum(ch * t)) ** 2 / (d ** 0.25 * n)
        hk = sum(ch[k] * v for k, v in E.items()) / 2
        c["ok"] += close(lv, val)
        c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
        c["hecke"] += close(hk, lv)
        if np.abs(ch.imag).max() > 1e-9 and abs(val) > 1e-9:
            c["cplx"] += 1
            c["ctl"] += close(lv, math.pi * abs(np.sum(ch.conjugate() * t)) ** 2 / (d ** 0.25 * n))
        alt = math.pi * abs(np.sum(ch * plain)) ** 2 / (d ** 0.25 * n)
        if not close(val, alt):
            c["plain_n"] += 1
            c["plain"] += close(lv, alt)
    return n, c


def twists(pari, e, d):
    """at φ = (·/n): π·ϑ_n(τ)²/(d^(1/4)·n) against L(E⁽ⁿ*⁾, 1) from PARI, at the split squarefree n < 400"""
    out = []
    for n in range(3, 400, 2):
        fa = pari.factor(n)
        ps = [int(p) for p in fa[0]]
        if any(int(x) > 1 for x in fa[1]) or any(leg(-d, p) != 1 for p in ps):
            continue
        _, b = base(ps, d)
        t = partial(n, b, d)
        sym = np.array([int(pari.kronecker(r, n)) for r in range(n)])
        val = math.pi * abs(np.sum(sym * t)) ** 2 / (d ** 0.25 * n)
        star = n if n % 4 == 1 else -n
        lv = float(pari.ellL1(pari.elltwist(e, star)))
        out.append((n, close(lv, val), abs(lv) < 1e-9))
    return out


def main():
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    pari.set_real_precision(40)
    for d in PS:
        e, coef, cond, agree, total = curve(pari, d)
        print(f"d = {d}: E = {coef}, conductor {cond}; a_p = ψ(π) + ψ(π̄) at {agree} of the {total} primes p < 500",
              flush=True)
        for ps in PS[d]:
            name = f"{math.prod(ps)} = {'·'.join(map(str, ps))}" if len(ps) > 1 else str(ps[0])
            n, b, c, _, _, _ = steps(ps, d)
            print(f"  n = {name}: {c['n']} lines ({c['mixed']} mixed); expansions at {c['exp']}, with x + 2m "
                  f"(control) at {c['exp_ctl']} of {c['exp_lines']}; Poisson sums at {c['poi']}, with Θ for conj Θ "
                  f"(control) at {c['poi_ctl']} of {c['poi_lines']}, without (−4/k) (control) at {c['plain_ctl']} of "
                  f"{c['plain_lines']}; per-line identities at {c['line']}, with ε = 1 (control) at "
                  f"{c['line_ctl']} of {c['line_lines']}", flush=True)
        for ps in PARI_PS[d]:
            n, c = against_pari(pari, ps, d)
            print(f"  n = {n}: {c['n']} characters nontrivial at each prime ({c['odd']} odd); the line at {c['ok']} "
                  f"({c['zero']} with both sides 0), the Hecke step at {c['hecke']}; worst functional equation "
                  f"2^{c['feq']:.0f}; ϑ_φ̄ (control) at {c['ctl']} of {c['cplx']}, θ_φ (control) at {c['plain']} of "
                  f"{c['plain_n']}", flush=True)
        out = twists(pari, e, d)
        print(f"  φ = (·/n) against L(E⁽ⁿ*⁾, 1) of PARI's twist, at the {len(out)} split squarefree n < 400: "
              f"{sum(ok for _, ok, _ in out)} of {len(out)} ({sum(z for _, _, z in out)} with L = 0)", flush=True)


if __name__ == "__main__":
    main()
