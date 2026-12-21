"""Law 217: Hopkins's sum against its principal term.

In the setting of (213), with Q₀ the principal class of discriminant −p, the terms θ_Q(τ)/θ_{Q₀}(τ) are ±1 (Hopkins,
Corollary 3.9), and θ_{[a,−b,c]} = θ_{[a,b,c]}. So the sum is θ_{Q₀} + 2 Σ over the pairs Q, Q⁻¹, and

    (217) Σ_Q θ_Q(τ) = h^ε(−p) θ_{Q₀}(τ),   h^ε(−p) ≡ h(−p) mod 4,   h^ε(−p) = (h(−p)/h*(−p)) H*

with h* = ±h ≡ 1 mod 4 and H* = ±H(p) ≡ 1 mod 4 of (52). With (52) then h^ε ≡ (h/h*) (λ/𝔭) s^−(m+1) e_(2m+2) mod 𝔭.
Where 2 is inert and θ_{Q₀} ≠ 0, the same pairing gives U^ε = c(Λ_{Q₀}) Σ_Q θ_Q/θ_{Q₀} ≡ Σ_Q c_Q mod 8, with c_Q the
moduli of (215); at d = 11 and 19 that is 2h(−p) − r(p)/2 with r(p) the count of (215).

The script checks both at the primes below --max and --max-inert, with H(p) and U(p) from the L-values of heegner.py.

Controls: h^ε ≡ 1 mod 4 in place of h(−p); and −U^ε in place of U^ε, at d = 11, 19 and 67, where U^ε ≡ 2 mod 4.

usage: uv run --with numpy python laws/hopkins_principal.py [--max 20000] [--max-inert 6000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from common import isprime, legendre
from heegner import CURVES, eis, eta2, lval
from hopkins_gross import ternary
from hopkins_signs import forms, theta_form

FIELDS = (7, 11, 19, 43, 67, 163)


def job(args):
    d, p = args
    try:
        t = next(x for x in range(1, 4 * p, 2) if (x * x + d) % (4 * p) == 0)
        tau = (-t + 1j * math.sqrt(d)) / (2 * p)
        fs = forms(-p)
        h = len(fs)
        unit = p ** 0.25 * eta2(d)
        th0 = theta_form(next(f for f in fs if f[0] == 1), tau, p)
        ths = [theta_form(f, tau, p) for f in fs]
        r = next(x for x in range(p) if (x * x - x + (d + 1) // 4) % p == 0 and (2 * x - 1 + t) % p == 0)
        L, err = lval(d, p, r)
        U = round(p ** 0.25 * abs(L) / (math.pi * eta2(d)))
        c = Counter(primes=1)
        if d == 7:
            ratios = [th / th0 for th in ths]
            he = round(sum(ratios).real)
            m = (p - 3) // 4
            s = -t % p
            lam = (1 + s) * pow(2, -1, p) % p
            hs = 1 if h % 4 == 1 else -1
            Hs = U if U % 4 == 1 else -U
            rhs = hs * legendre(lam, p) * pow(s, -(m + 1), p) * eis(p, 2 * m + 2, *CURVES[7][1:]) % p
            c["±1"] += all(min(abs(x - 1), abs(x + 1)) < 1e-8 for x in ratios)
            c["|h^ε| = H"] += abs(he) == U and abs(sum(ratios).imag) < 1e-6
            c["(217)"] += (he - h) % 4 == 0
            c["control"] += (he - 1) % 4 == 0
            c["= (h/h*) H*"] += he == hs * Hs
            c["mod 𝔭"] += (he - rhs) % p == 0
            return d, c
        c0 = abs(th0) / unit
        if c0 < 1e-6:
            c["θ_{Q₀} = 0"] += 1
            return d, c
        ue = sum(th / th0 for th in ths).real * c0
        Ue = round(ue)
        cs = sum(round(abs(th) / unit) for th in ths)
        c["signed"] += 1
        c["|U^ε| = U"] += abs(Ue) == U and abs(ue - Ue) < 1e-6
        c["(217)"] += (Ue - cs) % 8 == 0
        c["control"] += (-Ue - cs) % 8 == 0
        if d in (11, 19):
            c["2h − r/2"] += (Ue - 2 * h + ternary(d, p) // 2) % 8 == 0
        return d, c
    except Exception as ex:
        raise RuntimeError(repr(ex)) from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--max-inert", type=int, default=6000)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    tasks = [(d, p) for d in FIELDS for p in range(11, args.max if d == 7 else args.max_inert)
             if isprime(p) and p % 4 == 3 and p != d and legendre(-d, p) == 1]
    tot = {d: Counter() for d in FIELDS}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, c in pool.imap_unordered(job, tasks, chunksize=4):
            tot[d].update(c)
    c = tot[7]
    print(f"# primes p ≡ 3 mod 4 split in Q(√−d), below {args.max:,} at d = 7 and {args.max_inert:,} elsewhere")
    print(f"(217) d = 7: {c['primes']:,} p; θ_Q/θ_{{Q₀}} = ±1 at {c['±1']:,}, |h^ε| = H at {c['|h^ε| = H']:,}; "
          f"h^ε ≡ h(−p) mod 4 at {c['(217)']:,}, ≡ 1 (control) at {c['control']:,}; h^ε = (h/h*) H* at "
          f"{c['= (h/h*) H*']:,}; the congruence mod 𝔭 at {c['mod 𝔭']:,}")
    for d in FIELDS[1:]:
        c = tot[d]
        line = (f"(217) d = {d}: {c['primes']:,} p, θ_{{Q₀}} = 0 at {c['θ_{Q₀} = 0']:,}; at the other {c['signed']:,}, "
                f"|U^ε| = U at {c['|U^ε| = U']:,}, U^ε ≡ Σ c_Q mod 8 at {c['(217)']:,}, "
                f"−U^ε (control) at {c['control']:,}")
        if d in (11, 19):
            line += f"; U^ε ≡ 2h − r/2 mod 8 at {c['2h − r/2']:,}"
        print(line)


if __name__ == "__main__":
    main()
