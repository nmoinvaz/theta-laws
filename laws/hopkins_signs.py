"""Law 213: the sign of each class in Hopkins's sum (52), as a Jacobi symbol of its real Lagrangian.

Let p ≡ 3 mod 4 be prime with (p/7) = 1, K = Q(√−7), ω = (1 + √−7)/2, t odd with t² ≡ −7 mod 4p,
τ = (−t + √−7)/(2p) and 𝔭 = (p, (t + √−7)/2). For a form Q = [a, b, c] of discriminant −p let
θ_Q(τ) = Σ_(x,y) e^(2πiτ Q(x,y)), the terms of Hopkins's sum in (52).

For each class there are exactly eight pairs u, v ∈ O_K² with

    |u|² = 2c,  |v|² = 2a,  u₁v̄₁ + u₂v̄₂ = −b,  u₁v₂ − u₂v₁ a generator of 𝔭,

one real Lagrangian up to the units ±1 and the swap (z₁, z₂) ↦ (−z₂, z₁). Write U = (u v) = P + ωR with P, R integral
2×2, F(X, Y) = det(XP + YR) = AX² + BXY + CY², so that F(1, ω) = det U, and s = P₁₁R₁₂ − P₁₂R₁₁. For k ∈ Z let
A_k = F(1, −k) and B_k = B − 2kC. Then at every k with gcd(A_k, B_k − 2s) = 1

    (213) θ_Q(τ) = ε(A_k) ((−2(B_k − 2s))/|A_k|) |A_k|^½ √(F(1, ω)/A_k) θ₂(ω + k)²

with the Jacobi symbol, ε(A) = 1 at |A| ≡ 1 mod 4 and i·sgn(A) at |A| ≡ 3 mod 4, θ₂(z) = Σ_n e^(πi(n+½)²z), and
√(F(1, z)/A_k) continued in z from −k, where it is 1, to ω in the upper half-plane. F(1, z) has real roots, so the
branch exists. So |θ_Q(τ)| = p^¼ |θ₂(ω)|² at every class, and Hopkins's sign of Q is θ_Q(τ)/θ_Q₀(τ) for the principal
class Q₀.

The script finds every pair at every class, and checks (213) as complex numbers, against θ_Q(τ) summed directly, at
every pair and every valid k with |k| ≤ 3, at the primes below --max.

Controls: the symbol without −2, s = 0, the principal branch of √(F(1, ω)/A_k), ε = 1, and the pairs for 𝔭̄ in place
of 𝔭, each over the same (pair, k).

results/hopkins_signs.txt is the run at --max 12000.

usage: uv run --with numpy python laws/hopkins_signs.py [--max 6000] [--jobs 8]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime, jacobi

W = complex(0.5, math.sqrt(7) / 2)


def forms(D):
    """reduced forms (a, b, c) of discriminant D < 0"""
    out = []
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or (c == a and b < 0) or math.gcd(math.gcd(a, b), c) != 1:
                continue
            out.append((a, b, c))
        a += 1
    return out


def theta_form(f, tau, p):
    a, b, c = f
    T = 6 * p
    tot = 0j
    Y = int(math.sqrt(4 * a * T / p)) + 2
    for y in range(-Y, Y + 1):
        disc = b * b * y * y - 4 * a * (c * y * y - T)
        if disc < 0:
            continue
        x0 = (-b * y - math.sqrt(disc)) / (2 * a)
        x = np.arange(math.floor(x0), math.ceil(x0 + math.sqrt(disc) / a) + 1)
        tot += np.sum(np.exp(2j * np.pi * tau * (a * x * x + b * x * y + c * y * y)))
    return tot


def theta2(z, n=60):
    k = np.arange(-n, n) + 0.5
    return np.sum(np.exp(1j * np.pi * k * k * z))


def norm(z):
    x, y = z
    return x * x + x * y + 2 * y * y


def mul(z, w):
    return (z[0] * w[0] - 2 * z[1] * w[1], z[0] * w[1] + z[1] * w[0] + z[1] * w[1])


def conj(z):
    return (z[0] + z[1], -z[1])


def sub(z, w):
    return (z[0] - w[0], z[1] - w[1])


def div(z, w):
    """z/w in O_K, or None"""
    t = mul(z, conj(w))
    n = norm(w)
    return (t[0] // n, t[1] // n) if t[0] % n == 0 and t[1] % n == 0 else None


def elements(nmax):
    by = {}
    r = math.isqrt(4 * nmax) + 2
    for y in range(-r, r + 1):
        for x in range(-2 * r, 2 * r + 1):
            n = norm((x, y))
            if n <= nmax:
                by.setdefault(n, []).append((x, y))
    return by


def pairs(f, el):
    """all (u, v) with |u|² = 2c, |v|² = 2a and u·v̄ = −b, by solving for u₂"""
    a, b, c = f
    out = []
    for n1 in range(2 * a + 1):
        for z1 in el.get(n1, []):
            for z2 in el.get(2 * a - n1, []):
                v = (z1, z2)
                if z2 != (0, 0):
                    for m in range(2 * c + 1):
                        for w1 in el.get(m, []):
                            w2 = div(sub((-b, 0), mul(w1, conj(z1))), conj(z2))
                            if w2 is not None and norm(w2) == 2 * c - m:
                                out.append(((w1, w2), v))
                else:
                    w1 = div((-b, 0), conj(z1))
                    if w1 is not None:
                        for w2 in el.get(2 * c - norm(w1), []):
                            out.append(((w1, w2), v))
    return out


def data(u, v):
    """F = [A, B, C] and s from U = (u v) = P + ωR"""
    P = [[u[0][0], v[0][0]], [u[1][0], v[1][0]]]
    R = [[u[0][1], v[0][1]], [u[1][1], v[1][1]]]
    A = P[0][0] * P[1][1] - P[0][1] * P[1][0]
    C = R[0][0] * R[1][1] - R[0][1] * R[1][0]
    B = P[0][0] * R[1][1] + R[0][0] * P[1][1] - P[0][1] * R[1][0] - R[0][1] * P[1][0]
    s = P[0][0] * R[0][1] - P[0][1] * R[0][0]
    return A, B, C, s


def branch(A, B, C, k, principal=False):
    """√(F(1, ω)/F(1, −k)), continued from z = −k in the upper half-plane"""
    fw = A + B * W + C * W * W
    if principal:
        return cmath.sqrt(fw / (A - k * B + k * k * C))
    if C == 0:
        roots = [-A / B]
    else:
        d = math.sqrt(B * B - 4 * A * C)
        roots = [(-B + d) / (2 * C), (-B - d) / (2 * C)]
    out = 1
    for r in roots:
        out *= cmath.sqrt((W - r) / (-k - r))
    return out


def rhs(A, B, C, s, k, th2, variant=None):
    Ak, Bk = A - k * B + k * k * C, B - 2 * k * C
    X = Bk - 2 * s if variant != "s0" else Bk
    if math.gcd(X, Ak) != 1:
        return None
    J = jacobi((X if variant == "no-2" else -2 * X) % abs(Ak), abs(Ak)) if abs(Ak) > 1 else 1
    eps = 1 if (abs(Ak) % 4 == 1 or variant == "eps1") else 1j * (1 if Ak > 0 else -1)
    return eps * J * math.sqrt(abs(Ak)) * branch(A, B, C, k, variant == "principal") * th2[k]


def job(p):
    try:
        t = next(x for x in range(1, 4 * p, 2) if (x * x + 7) % (4 * p) == 0)
        tau = (-t + 1j * math.sqrt(7)) / (2 * p)
        gen = ((t - 1) // 2, 1)                                                 # (t + √−7)/2
        th2 = {k: theta2(W + k) ** 2 for k in range(-3, 4)}
        fs = forms(-p)
        el = elements(2 * max(f[2] for f in fs))
        c = Counter()
        signs = {}
        for f in fs:
            th = theta_form(f, tau, p)
            mine, other = [], []
            for u, v in pairs(f, el):
                det = sub(mul(u[0], v[1]), mul(u[1], v[0]))
                assert norm(det) == p
                (mine if div(gen, det) is not None else other).append((u, v))
            c["classes"] += 1
            c["eight pairs for 𝔭"] += len(mine) == 8
            c["eight pairs for 𝔭̄"] += len(other) == 8
            for group, tag in ((mine, ""), (other, "𝔭̄ ")):
                for u, v in group:
                    A, B, C, s = data(u, v)
                    for k in range(-3, 4):
                        for var in ((None, "no-2", "s0", "principal", "eps1") if not tag else (None,)):
                            val = rhs(A, B, C, s, k, th2, var)
                            if val is not None:
                                key = tag + (var or "(213)")
                                c[key + " tried"] += 1
                                c[key + " holds"] += abs(val - th) < 1e-8 * abs(th)
            signs[f] = th
        h0 = signs[(1, 1, (p + 1) // 4)]
        hs = sum(round((v / h0).real) for v in signs.values())
        c["unit ratios"] += sum(abs(abs(v / h0) - 1) < 1e-8 and abs((v / h0).imag) < 1e-8 for v in signs.values())
        return p, c, hs
    except Exception as ex:
        raise RuntimeError(repr(ex)) from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=6000)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    ps = [p for p in range(11, args.max) if isprime(p) and p % 4 == 3 and pow(p, 3, 7) == 1]
    tot = Counter()
    with multiprocessing.Pool(args.jobs) as pool:
        for p, c, hs in pool.imap(job, ps):
            tot.update(c)
    n = tot["classes"]
    print(f"# primes p ≡ 3 mod 4 with (p/7) = 1 below {args.max:,}: {len(ps)} p, {n:,} classes")
    print(f"(213) eight pairs for 𝔭 at {tot['eight pairs for 𝔭']:,} of {n:,} classes, eight for 𝔭̄ at "
          f"{tot['eight pairs for 𝔭̄']:,}")
    print(f"(213) θ_Q(τ) as complex numbers at {tot['(213) holds']:,} of {tot['(213) tried']:,} (pair, k), "
          "every pair, every valid |k| ≤ 3")
    print(f"(213) θ_Q(τ)/θ_Q₀(τ) = ±1 at {tot['unit ratios']:,} of {n:,} classes")
    for var, name in (("no-2", "without −2"), ("s0", "s = 0"), ("principal", "principal branch"), ("eps1", "ε = 1"),
                      ("𝔭̄ (213)", "pairs for 𝔭̄")):
        print(f"(213) {name} (control) at {tot[var + ' holds']:,} of {tot[var + ' tried']:,} (pair, k)")


if __name__ == "__main__":
    main()
