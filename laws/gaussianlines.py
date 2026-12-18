"""Law (178), the L line over Q(i) at every character, and each step of its proof.

Let ψ_κ(β) = i^(κc/2)·β for primary β = a + ci (a odd, c even, a + c ≡ 1 mod 4), κ = 0, 1, 2, 3: the Hecke
characters of y² = x³ − x, y² = x³ − 2x, y² = x³ + x and y² = x³ + 2x, of conductor 32, 256, 64 and 256. Let n be
squarefree with every prime ≡ 1 mod 4, b² ≡ −1 mod n², w = (b + i)/(16n²), q = ∏ q_p with i ≡ b mod q_p, and φ a
character of (Z/n)* nontrivial at each prime of n. With S_φ(w) = Σ_{k ≡ 1 mod 4} φ(k)·e(k²w) and
θ_φ(τ) = Σ_k φ(k)·e(k²τ):

    y² = x³ − x     L(E ⊗ φ, 1) = π·|S_φ(w)|²/(2n)           b odd
    y² = x³ + 2x    L(E ⊗ φ, 1) = π·|S_φ(w)|²/n              b even
    y² = x³ + x     L(E ⊗ φ, 1) = π·|θ_φ(8w)|²/(2√2·n)       b odd
    y² = x³ − 2x    L(E ⊗ φ, 1) = 0

L(E ⊗ φ, s) = Σ_β φ(β̄/β mod q)·ψ_κ(β)·Nβ^(−s) over primary β prime to n.

The proof, with the line of u ∈ (Z/n)*: m = ∏_{p ∤ u − 1} p, n' = n/m, h ≡ (1 + u)/(1 − u) mod m, x odd with
x ≡ bh mod m, 𝔟 = mZ + n'(x + i)Z, z = n'(x + i)/m, Θ(w) = Σ_{γ ∈ Z[i]} e(Nγ·w), Θ'(w) = Σ_{p + qi} (−1)^q e(Nγ·w):

    Hecke    L = Σ_u φ(u)·E_κ(𝔟_u), E_κ(𝔟) = Σ_{β ∈ 𝔟 primary} i^(κc/2)/β̄
    expand   (4m/π)·E_0 = conj Θ(z/2), (2m/π)·E_3 = conj Θ'(z/2), (4m/π)·E_2 = conj Θ(z/2 + ½), E_1 = 0
    Poisson  T_u = (n/(2m))·conj Θ(z/2) at b odd, (n/(2m))·conj Θ'(z/2) at b even, over k ≡ l ≡ 1 mod 4;
             T_u = (n/(√2·m))·conj Θ(z/2 + ½) over all k, l at 8w, b odd
    so       T_u = (2n/π)·E_0, (n/π)·E_3 and (2√2·n/π)·E_2 at every line.

Checks: a_p of each curve against ψ_κ; each step at every line of several n, mixed lines included; the line against
PARI at every φ of several n, for each curve, and at even φ the form π·|θ_φ(τ_n)|²/(4√2·n) of y² = x³ − x; at
φ = (·/n), against L(E⁽ⁿ⁾, 1) from PARI's twist of each curve; at the quartic φ mod a prime, against the quartic
twists y² = x³ ∓ px and y² = x³ ∓ p³x.

Controls, counted at the lines where they predict a different value: x + m for x in the expansion; Θ for conj Θ in
the Poisson step; T_u at the other parity of b in the line; θ_φ(w) for S_φ(w), and S_φ̄ for S_φ, against PARI.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/gaussianlines.py
"""

import math

import cypari2
import numpy as np

from hexcomposite import crt
from ringclass import hecke
from sqrt2lines import characters, close
from sqrt7lines import lseries

CURVES = {0: (1, 32, "y² = x³ − x"), 1: (2, 256, "y² = x³ − 2x"), 2: (-1, 64, "y² = x³ + x"),
          3: (-2, 256, "y² = x³ + 2x")}
PS = ([5], [13], [17], [29], [37], [41], [53], [5, 13], [5, 17], [5, 29], [13, 17], [5, 37])
PARI_PS = ([5], [13], [17], [29], [5, 13], [5, 17])


def base(ps, parity):
    """n and b ≡ parity mod 2 with b² ≡ −1 mod n²"""
    n = math.prod(ps)
    rs = []
    for p in ps:
        r = next(r for r in range(p) if (r * r + 1) % p == 0)
        rs.append((r - (r * r + 1) * pow(2 * r, -1, p * p)) % (p * p))
    b = crt([crt(rs, [p * p for p in ps]), parity], [n * n, 2])
    assert (b * b + 1) % (n * n) == 0
    return n, b


def partial(n, w, sel):
    """Σ_{k ≡ r mod n, sel(k)} e(k²w) for each r mod n"""
    top = int(math.sqrt(45 / (2 * math.pi * w.imag))) + 8
    k = np.arange(-top, top + 1)
    k = k[sel(k)]
    out = np.zeros(n, complex)
    np.add.at(out, k % n, np.exp(2j * np.pi * w * k.astype(float) ** 2))
    return out


def sums(n, b):
    """the partial sums of S at b odd and b even, of θ at 8w and at w, b odd, and of θ at τ_n = (b + i)/(2n²),
    b even"""
    bo, be = b
    one = lambda k: k % 4 == 1  # noqa: E731
    return dict(S0=partial(n, (bo + 1j) / (16 * n * n), one), S3=partial(n, (be + 1j) / (16 * n * n), one),
                th=partial(n, (bo + 1j) / (2 * n * n), lambda k: k == k),
                plain=partial(n, (bo + 1j) / (16 * n * n), lambda k: k == k),
                tn=partial(n, (be + 1j) / (2 * n * n), lambda k: k == k))


def weight(kappa):
    """i^(κc/2) at primary a + ci, else 0"""
    def wt(a, c):
        if a % 2 == 0 or c % 2 or (a + c) % 4 != 1:
            return 0
        return 1j ** (kappa * (c // 2) % 4)
    return wt


def reduced(v1, v2):
    def dot(v, w):
        return v[0] * w[0] + v[1] * w[1]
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


def eis(v1, v2, wt):
    """Σ_{β ∈ v1Z + v2Z} w(β)/β̄, Hecke-regularized, in a reduced basis; w depends on β mod 8"""
    v1, v2 = reduced(v1, v2)
    c = np.array([[wt(j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]) for k in range(8)] for j in range(8)], complex)
    z1, z2 = complex(*v1), complex(*v2)
    # Σ w(β)/β̄ = conj Σ conj w(β)/β
    return hecke(c.conjugate(), 8, z2 / z1).conjugate() / z1.conjugate()


def theta(w, flip=False):
    """Θ(w) = (Σ_p e(p²w))², or Θ'(w) with (−1)^q on the second factor"""
    r = int(math.sqrt(45 / (2 * math.pi * w.imag))) + 3
    a = np.arange(-r, r + 1).astype(float)
    s = np.exp(2j * np.pi * w * a ** 2)
    return complex(s.sum() * (s * (1 - 2 * (np.arange(-r, r + 1) % 2))).sum() if flip else s.sum() ** 2)


def line(ps, n, b, u, shift=0):
    """m, n', x odd and z of the line of u, or with x + m·shift"""
    m = math.prod(p for p in ps if (u - 1) % p)
    x = crt([b * (1 + u) * pow(1 - u, -1, m) % m, 1], [m, 2]) if m > 1 else 1
    x += m * shift
    return m, n // m, x, n // m * (x + 1j) / m


def steps(ps):
    """the expansion, the Poisson sum and the per-line identity at every line"""
    n, bo = base(ps, 1)
    _, be = base(ps, 0)
    t = sums(n, (bo, be))
    idx = np.arange(n)
    keys = ("exp", "poi", "line")
    c = dict(n=0, mixed=0, zero=0, **{f"{k}{j}": 0 for k in keys for j in (0, 2, 3)})
    for key in keys:
        c[key + "_ctl"], c[key + "_lines"] = 0, 0

    def control(key, lhs, good, bad):
        """a control counts only where it predicts a different value"""
        if not close(good, bad):
            c[key + "_lines"] += 1
            c[key + "_ctl"] += close(lhs, bad)

    E = {}
    for u in (u for u in range(1, n) if math.gcd(u, n) == 1):
        m, n1, x, z = line(ps, n, bo, u)
        z_ctl = line(ps, n, bo, u, 1)[3]
        e = {k: eis((m, 0), (n1 * x, n1), weight(k)) for k in range(4)}
        g0, g3, g2 = theta(z / 2).conjugate(), theta(z / 2, True).conjugate(), theta(z / 2 + 0.5).conjugate()
        c["n"] += 1
        c["mixed"] += 1 < m < n
        c["zero"] += abs(e[1]) < 1e-9
        lhs = 4 * m / math.pi * e[0]
        c["exp0"] += close(lhs, g0)
        control("exp", lhs, g0, theta(z_ctl / 2).conjugate())
        c["exp3"] += close(2 * m / math.pi * e[3], g3)
        c["exp2"] += close(4 * m / math.pi * e[2], g2)
        T0 = np.sum(t["S0"][u * idx % n] * t["S0"].conjugate())
        T3 = np.sum(t["S3"][u * idx % n] * t["S3"].conjugate())
        T2 = np.sum(t["th"][u * idx % n] * t["th"].conjugate())
        k = n / (2 * m)
        c["poi0"] += close(T0, k * g0)
        control("poi", T0, k * g0, k * g0.conjugate())
        c["poi3"] += close(T3, k * g3)
        c["poi2"] += close(T2, n / (math.sqrt(2) * m) * g2)
        c["line0"] += close(T0, 2 * n / math.pi * e[0])
        if not close(T0, T3):
            c["line_lines"] += 1
            c["line_ctl"] += close(T3, 2 * n / math.pi * e[0])
        c["line3"] += close(T3, n / math.pi * e[3])
        c["line2"] += close(T2, 2 * math.sqrt(2) * n / math.pi * e[2])
        E[u] = e
    return n, bo, c, t, E


def lattice(n, b, top):
    """primary β = a + ci prime to n with Nβ ≤ top: Nβ, β, u = β̄/β mod q, c"""
    lim = math.isqrt(top) + 2
    A, C = np.meshgrid(np.arange(-lim, lim + 1), np.arange(-lim, lim + 1))
    A, C = A.ravel(), C.ravel()
    N = A * A + C * C
    ok = (A % 2 == 1) & (C % 2 == 0) & ((A + C) % 4 == 1) & (N <= top) & (np.gcd(N, n) == 1)
    A, C, N = A[ok], C[ok], N[ok]
    r = b % n
    u = (A - C * r) % n * np.array([pow(int(v), -1, n) for v in (A + C * r) % n]) % n
    return N, A + 1j * C, u, C


def curve(pari, kappa):
    """a_p of y² = x³ − Dx against ψ_κ(π) + ψ_κ(π̄) at the odd p < 500"""
    D, _, _ = CURVES[kappa]
    e = pari.ellinit([0, 0, 0, -D, 0])
    agree = total = 0
    wt = weight(kappa)
    for p in (p for p in range(3, 500) if pari.isprime(p)):
        total += 1
        if p % 4 == 3:
            agree += int(pari.ellap(e, p)) == 0
            continue
        r = math.isqrt(p)
        a, c = next((a, c) for a in range(-r, r + 1) for c in range(-r, r + 1) if a * a + c * c == p and wt(a, c))
        ap = 2 * (wt(a, c) * complex(a, c)).real
        agree += abs(int(pari.ellap(e, p)) - ap) < 1e-9
    return e, int(pari.ellglobalred(e)[0]), agree, total


def value(kappa, ch, t, n):
    """the right side of (178) at φ"""
    if kappa == 0:
        return math.pi * abs(np.sum(ch * t["S0"])) ** 2 / (2 * n)
    if kappa == 3:
        return math.pi * abs(np.sum(ch * t["S3"])) ** 2 / n
    if kappa == 2:
        return math.pi * abs(np.sum(ch * t["th"])) ** 2 / (2 * math.sqrt(2) * n)
    return 0.0


def against_pari(pari, ps):
    """the line at every φ nontrivial at each p | n, against PARI, for each curve"""
    n, bo, _, t, E = steps(ps)
    top = 40 * 256 * n
    N, beta, u, C = lattice(n, bo, top)
    out = {}
    for kappa, (_, cond, _) in CURVES.items():
        c = dict(n=0, odd=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, plain=0, plain_n=0, tn=0, tn_n=0, feq=-999)
        wt = 1j ** (kappa * (C // 2) % 4)
        for ch in characters(ps):
            c["n"] += 1
            c["odd"] += ch[-1].real < 0
            a = np.zeros(top + 1, complex)
            np.add.at(a, N, beta * wt * ch[u])
            assert np.abs(a.imag).max() < 1e-6
            lv, feq = lseries(pari, a.real, cond * n * n)
            c["feq"] = max(c["feq"], feq)
            val = value(kappa, ch, t, n)
            hk = sum(ch[k] * v[kappa] for k, v in E.items())
            c["ok"] += close(lv, val)
            c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
            c["hecke"] += close(hk, lv)
            if kappa in (0, 3) and np.abs(ch.imag).max() > 1e-9 and abs(val) > 1e-9:
                c["cplx"] += 1
                c["ctl"] += close(lv, value(kappa, ch.conjugate(), t, n))
            alt = math.pi * abs(np.sum(ch * t["plain"])) ** 2 / (2 * n)
            if kappa == 0 and not close(val, alt):
                c["plain_n"] += 1
                c["plain"] += close(lv, alt)
            if kappa == 0 and ch[-1].real > 0:
                c["tn_n"] += 1
                c["tn"] += close(lv, math.pi * abs(np.sum(ch * t["tn"])) ** 2 / (4 * math.sqrt(2) * n))
        out[kappa] = c
    return n, out


def twists(pari, curves):
    """at φ = (·/n): the right side of (178) against L(E⁽ⁿ⁾, 1) from PARI, at the squarefree n < 400 with every
    prime ≡ 1 mod 4"""
    out = {k: [] for k in curves}
    for n in range(5, 400, 4):
        fa = pari.factor(n)
        ps = [int(p) for p in fa[0]]
        if any(int(x) > 1 for x in fa[1]) or any(p % 4 != 1 for p in ps):
            continue
        _, bo = base(ps, 1)
        _, be = base(ps, 0)
        t = sums(n, (bo, be))
        sym = np.array([int(pari.kronecker(r, n)) for r in range(n)])
        for kappa, e in curves.items():
            val = value(kappa, sym, t, n)
            lv = float(pari.ellL1(pari.elltwist(e, n)))
            out[kappa].append((n, close(lv, val), abs(lv) < 1e-9))
    return out


def quartic(pari, curves):
    """at the two quartic φ mod a prime p ≡ 1 mod 4 < 400: the right side of (178) for y² = x³ − x and y² = x³ + x
    against L(1) of y² = x³ ∓ px and y² = x³ ∓ p³x from PARI, as a pair"""
    out = {0: [0, 0, 0], 2: [0, 0, 0]}
    for p in (p for p in range(5, 400, 4) if pari.isprime(p)):
        n, bo = base([p], 1)
        _, be = base([p], 0)
        t = sums(n, (bo, be))
        chs = [ch for ch in characters([p]) if np.abs(ch ** 2 - np.where(ch != 0, 1, 0)).max() > 1e-9
               and np.abs(ch ** 4 - np.where(ch != 0, 1, 0)).max() < 1e-9]
        assert len(chs) == 2
        for kappa, sgn in ((0, -1), (2, 1)):
            ours = sorted(value(kappa, ch, t, n) for ch in chs)
            theirs = sorted(float(pari.ellL1(pari.ellinit([0, 0, 0, sgn * D, 0]))) for D in (p, p ** 3))
            out[kappa][0] += 1
            out[kappa][1] += all(close(a, b) for a, b in zip(ours, theirs))
            out[kappa][2] += sum(abs(b) < 1e-9 for b in theirs)
    return out


def main():
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    pari.set_real_precision(40)
    curves = {}
    for kappa, (D, cond, name) in CURVES.items():
        e, conductor, agree, total = curve(pari, kappa)
        assert conductor == cond
        curves[kappa] = e
        print(f"κ = {kappa}: {name}, conductor {conductor}; a_p = ψ_κ(π) + ψ_κ(π̄) at {agree} of the {total} odd "
              f"primes p < 500", flush=True)
    for ps in PS:
        name = f"{math.prod(ps)} = {'·'.join(map(str, ps))}" if len(ps) > 1 else str(ps[0])
        n, _, c, _, _ = steps(ps)
        print(f"n = {name}: {c['n']} lines ({c['mixed']} mixed); expansions at {c['exp0']}, {c['exp3']}, "
              f"{c['exp2']} (κ = 0, 3, 2), E_1 = 0 at {c['zero']}, with x + m (control) at {c['exp_ctl']} of "
              f"{c['exp_lines']}; Poisson sums at {c['poi0']}, {c['poi3']}, {c['poi2']}, with Θ for conj Θ (control) "
              f"at {c['poi_ctl']} of {c['poi_lines']}; per-line identities at {c['line0']}, {c['line3']}, "
              f"{c['line2']}, T_u at b even for b odd (control) at {c['line_ctl']} of {c['line_lines']}", flush=True)
    for ps in PARI_PS:
        n, out = against_pari(pari, ps)
        for kappa, c in out.items():
            extra = ""
            if kappa in (0, 3):
                extra = f"; S_φ̄ (control) at {c['ctl']} of {c['cplx']}"
            if kappa == 0:
                extra += (f", θ_φ(w) (control) at {c['plain']} of {c['plain_n']}; π·|θ_φ(τ_n)|²/(4√2·n) at "
                          f"{c['tn']} of the {c['tn_n']} even φ")
            print(f"n = {n}, κ = {kappa}: {c['n']} characters nontrivial at each prime ({c['odd']} odd); the line "
                  f"at {c['ok']} ({c['zero']} with both sides 0), the Hecke step at {c['hecke']}; worst functional "
                  f"equation 2^{c['feq']:.0f}{extra}", flush=True)
    for kappa, (k, ok, z) in quartic(pari, curves).items():
        name = "x³ − px and y² = x³ − p³x" if kappa == 0 else "x³ + px and y² = x³ + p³x"
        print(f"κ = {kappa}: at the two quartic φ mod each of the {k} primes p ≡ 1 mod 4 below 400, against L(1) of "
              f"y² = {name}: {ok} of {k} ({z} of the {2 * k} L(1) are 0)", flush=True)
    out = twists(pari, curves)
    for kappa, rows in out.items():
        print(f"κ = {kappa}: φ = (·/n) against L(E⁽ⁿ⁾, 1) of PARI's twist, at the {len(rows)} squarefree n < 400 "
              f"with every prime ≡ 1 mod 4: {sum(ok for _, ok, _ in rows)} of {len(rows)} "
              f"({sum(z for _, _, z in rows)} with L = 0)", flush=True)


if __name__ == "__main__":
    main()
