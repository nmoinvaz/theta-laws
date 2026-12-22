"""f = θ_Q(τ)/η(Nτ)² of (247) as a function for class polynomials, against j.

At each D the points τ_X of (247) are taken from a form of each class with N ∤ a_X. The script prints the sums of
log⁺|j| at the reduced points and of log⁺|f/c| at τ_X, c = 2^((1 − (D/2))/2) N^(1/4), and their ratio. f^24 has
2(N + 1) poles on X_0(N) and j has N + 1, so the ratio tends to 12.

usage: uv run --with cypari2 python laws/hopkins_height.py [--N 7] [--Q 1 1 2] [--D -1039 -10079 -100019 -1000039]
"""

import argparse
import math

import cypari2

pari = cypari2.Pari()
pari.set_real_precision(60)


def reduced(D):
    out = []
    for a in range(1, math.isqrt(-D // 3) + 1):
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or (b < 0 and a == c) or math.gcd(a, b, c) != 1:
                continue
            out.append((a, b, c))
    return out


def theta(Q, t):
    a, b, c = Q
    q = pari.exp(2 * pari.Pi() * pari.I() * t)
    top = 80 / (2 * math.pi * float(pari.imag(t)))
    s = 0
    ymax = int(math.sqrt(4 * a * top / (4 * a * c - b * b))) + 1
    for y in range(-ymax, ymax + 1):
        disc = b * b * y * y - 4 * a * (c * y * y - top)
        if disc < 0:
            continue
        r = math.sqrt(disc)
        for x in range(math.floor((-b * y - r) / (2 * a)) - 1, math.ceil((-b * y + r) / (2 * a)) + 2):
            v = a * x * x + b * x * y + c * y * y
            if v <= top:
                s += q ** v
    return s


def sums(D, N, Q):
    beta = next(t for t in range(N) if (t * t - D) % N == 0)
    sq = pari.sqrt(D)
    lc = 0.25 * math.log(N) + (1 - int(pari.kronecker(D, 2))) / 2 * math.log(2)
    forms = reduced(D)
    mj = mf = 0.0
    for a0, b0, c0 in forms:
        reps = [(a0, b0), (c0, -b0), (a0 + b0 + c0, b0 + 2 * c0), (a0 - b0 + c0, 2 * c0 - b0)]
        a, bx = next(r for r in reps if r[0] % N)
        b = int(pari.lift(pari.chinese(pari.Mod(bx, 2 * a), pari.Mod(beta, N))))
        assert (b * b - D) % (4 * a * N) == 0
        t = (-b + sq) / (2 * a * N)
        f = theta(Q, t) / pari.eta(N * t, 1) ** 2
        mj += max(0.0, float(pari.log(pari.abs(pari.ellj((-b0 + sq) / (2 * a0))))))
        mf += max(0.0, float(pari.log(pari.abs(f))) - lc)
    return len(forms), mj, mf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=7)
    ap.add_argument("--Q", type=int, nargs=3, default=[1, 1, 2])
    ap.add_argument("--D", type=int, nargs="*", default=[-1039, -10079, -100019, -1000039])
    a = ap.parse_args()
    print(f"N = {a.N}, Q = {a.Q}: D, h, sum of log⁺|j|, sum of log⁺|f/c|, ratio")
    for D in a.D:
        assert pari.isfundamental(D) and pari.kronecker(D, a.N) == 1
        h, mj, mf = sums(D, a.N, tuple(a.Q))
        print(f"{D:>9} {h:>5} {mj:10.1f} {mf:9.1f} {mj / mf:6.2f}", flush=True)


if __name__ == "__main__":
    main()
