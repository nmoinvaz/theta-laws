"""Law 215: the vanishing terms of Hopkins's sum as Gross points, and each term's modulus from the class of its lattice.

In the setting of (214), let Z(p) be the number of classes Q of discriminant −p with u, v ∈ O_K² as in (214): the
vanishing terms where 2 is inert, and every class at d = 7. Then

    (215) Z(p) = ¼ #{(y, w, z) ∈ Z³ : 4y² + 4yw + (d + 1)w² + dz² = p}.

The form is Gross's ternary lattice of the maximal order Z⟨1, i, (1 + j)/2, (i + k)/2⟩ of (−1, −d), whose norm form
is the hermitian form of O_K². And |θ_Q(τ)| (d/(4p))^¼ is the invariant |θ(Ω)| (det Im Ω)^¼ of the theta constant
at Ω = τM_Q, as det Im(τM_Q) = d/(4p): |θ_Q(τ)| / (p^¼ |η(z_d)|²) is a constant c of the class of Λ_Q.

The script checks (215) at the primes below --max, and labels each Λ_Q by the number of its vectors of each norm up
to 16 to check that c is one value per label and that the labels are as many as the types of maximal orders.

Controls: the count without the parity, 4y² + 4yw + dw² + dz² in place of the form; and for c, the theta constant at
the characteristic (1, 0, 0, 0) in place of 0, at the primes below --max-control.

usage: uv run --with numpy --with cypari2 python laws/hopkins_gross.py [--max 3000] [--max-control 600] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter, defaultdict

import numpy as np

from common import isprime
from heegner import eta2
from hopkins_signs import forms, theta_form
from hopkins_zero import FIELDS, elements, lagrangian

TYPES = {7: 1, 11: 2, 19: 2, 43: 3, 67: 4, 163: 8}
NORMS = 16


def ternary(d, n, parity=True):
    """#{(y, w, z) : (2y + w)² + d w² + d z² = n}, or with 2y in place of 2y + w"""
    c = 0
    for z in range(-math.isqrt(n // d) - 1, math.isqrt(n // d) + 2):
        for w in range(-math.isqrt(n // d) - 1, math.isqrt(n // d) + 2):
            r = n - d * (w * w + z * z)
            if r < 0:
                continue
            a = math.isqrt(r)
            if a * a == r:
                c += sum(1 for s in {a, -a} if (s - w) % 2 == 0) if parity else sum(1 for s in {a, -a} if s % 2 == 0)
    return c


def theta_char(om, m):
    ev = np.linalg.eigvalsh(om.imag).min()
    r = np.arange(-int(math.sqrt(40 / (math.pi * ev))) - 3, int(math.sqrt(40 / (math.pi * ev))) + 4)
    a, b = np.meshgrid(r + m[0] / 2, r + m[1] / 2, indexing="ij")
    q = om[0, 0] * a * a + 2 * om[0, 1] * a * b + om[1, 1] * b * b
    return np.sum(np.exp(1j * np.pi * q + 1j * np.pi * (a * m[2] + b * m[3])))


def label(pari, f, tau):
    a, b, c = f
    m = np.array([[2 * a, b], [b, 2 * c]], dtype=float)
    adj = np.array([[2 * c, -b], [-b, 2 * a]], dtype=float)
    basis = [np.array([1, 0], dtype=complex), np.array([0, 1], dtype=complex), tau * m[:, 0], tau * m[:, 1]]
    g = np.array([[(x @ adj @ y.conj()).real for y in basis] for x in basis])
    g2 = np.rint(2 * g).astype(int)
    assert np.allclose(2 * g, g2, atol=1e-6)
    vs = pari.qfminim(pari.matrix(4, 4, [int(v) for v in g2.flatten()]), 2 * NORMS, 10**6)[2]
    cnt = Counter()
    for j in range(int(pari.matsize(vs)[1])):
        v = np.array([int(vs[i, j]) for i in range(4)])
        cnt[int(v @ g2 @ v) // 2] += 2
    return tuple(cnt.get(n, 0) for n in range(1, NORMS + 1))


def job(args):
    d, p, control = args
    try:
        import cypari2
        pari = cypari2.Pari()
        pari.allocatemem(400 * 10**6, silent=True)
        t = next(x for x in range(1, 4 * p, 2) if (x * x + d) % (4 * p) == 0)
        tau = (-t + 1j * math.sqrt(d)) / (2 * p)
        fs = forms(-p)
        by = elements(d, 2 * max(f[2] for f in fs))
        unit = p ** 0.25 * eta2(d)
        z = 0
        out = []
        for f in fs:
            z += lagrangian(d, 2 * f[2], 2 * f[0], f[1], by)
            v = round(abs(theta_form(f, tau, p)) / unit, 6)
            a, b, c = f
            w = None
            if control:
                om = tau * np.array([[2 * a, b], [b, 2 * c]])
                w = round(abs(theta_char(om, (1, 0, 0, 0))) / unit, 4)
            out.append((label(pari, f, tau), v, w))
        return d, p, z, ternary(d, p), ternary(d, p, False), out
    except Exception as ex:
        raise RuntimeError(repr(ex)) from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--max-control", type=int, default=600)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    tasks = [(d, p, p < args.max_control) for d in FIELDS for p in range(5, args.max)
             if isprime(p) and p % 4 == 3 and p != d and pow(-d % p, (p - 1) // 2, p) == 1]
    tot = {d: Counter() for d in FIELDS}
    vals = {d: defaultdict(Counter) for d in FIELDS}
    ctl = {d: defaultdict(set) for d in FIELDS}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, p, z, r, r0, out in pool.imap_unordered(job, tasks):
            c = tot[d]
            c["primes"] += 1
            c["classes"] += len(out)
            c["Z"] += z
            c["(215)"] += r == 4 * z
            c["control"] += r0 == 4 * z
            for lab, v, w in out:
                vals[d][lab][v] += 1
                if w is not None:
                    ctl[d][lab].add(w)
    print(f"# primes p ≡ 3 mod 4 below {args.max:,} split in Q(√−d), every class of discriminant −p")
    for d in FIELDS:
        c = tot[d]
        labs = vals[d]
        one = sum(1 for lab in labs if len(labs[lab]) == 1)
        print(f"(215) d = {d}: {c['primes']} p, {c['classes']:,} classes, Z = {c['Z']:,}; "
              f"Z(p) = r/4 at {c['(215)']} of {c['primes']} p, without the parity (control) at {c['control']}; "
              f"{len(labs)} labels of Λ_Q, "
              f"{TYPES[d]} types; c one value at {one} of {len(labs)} labels, the theta constant at (1, 0, 0, 0) "
              f"(control, p < {args.max_control:,}) at {sum(1 for s in ctl[d].values() if len(s) == 1)} of "
              f"{len(ctl[d])}")
        for lab in sorted(labs, key=lambda x: min(labs[x])):
            n = sum(labs[lab].values())
            cs = ", ".join(f"{v:g}" for v in sorted(labs[lab]))
            print(f"    c = {cs}: {n:,} classes, share {n / c['classes']:.3f}, "
                  f"norms 1–{NORMS}: {' '.join(map(str, lab))}")


if __name__ == "__main__":
    main()
