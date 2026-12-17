"""Checks for the inert-p proofs of (59), (60) and (61) in proofs/inert-p.md.

For p inert in K and a character χ of F_(p²)^× of order n < p² − 1 with (p² − 1)/n odd, write M = (p² − 1)/n and
k_e = eM + 1 for e prime to n, the weights of the laws. With i_p ∘ χ = ω^M, Rubin's χ for φ_e = χ^e β has
r_e ≡ 1 − p e M (mod p² − 1). The script checks, at every case of the laws' ranges:

- r_e = k_(e') with e' ≡ −pe (mod n), so e ↦ r_e is onto the k_e, and every r_e is even and at least 4;
- Σ_e (r_e − 1) = (p² − 1) φ(n)/2 and 4 | φ(n);
- e ↦ −pe has no fixed point mod n, so the V_e pair off as complex conjugates;
- χ_R = ω^(p e M − 1) is not ω^(−(p+1)), the restriction of ω_K^(−1);
- the proof covers (p, n) exactly where no r_e is 1 or 2 mod p, and this is exactly p > 2n;
  Rubin's Theorem 4 alone, which also leaves out r ≡ 3, covers exactly p > 3n;
- an r_e ≡ 0 mod p, which Theorem 4 allows, occurs only where p < n, beside an r_e ≡ 1.

It lists the covered cases of each law and counts them against the laws' checks.

usage: uv run -q --with numpy python proofs/inert-p/rubin.py
"""

import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "laws"))

from common import isprime, legendre  # noqa: E402

DS = (2, 7, 11, 19, 43, 67, 163)


def inert(d, p):
    return p > 3 and p != d and legendre(-d, p) == -1


def v2(n):
    return (n & -n).bit_length() - 1


def case(p, n):
    """the checks at one (p, n); returns (covered, covered by Theorem 4 alone)"""
    q1 = p * p - 1
    assert n < q1 and q1 % n == 0 and (q1 // n) % 2 == 1
    M = q1 // n
    units = [e for e in range(1, n) if math.gcd(e, n) == 1]
    f = len(units)
    assert f % 4 == 0
    k = {e: e * M + 1 for e in units}
    r = {}
    for e in units:
        re = (1 - p * e * M) % q1
        e2 = (-p * e) % n
        assert re == k[e2], (p, n, e)
        assert re % 2 == 0 and re >= 4
        assert (p * e * M - 1) % q1 != (-(p + 1)) % q1
        r[e] = re
    assert sorted(r.values()) == sorted(k.values())
    assert sum(x - 1 for x in r.values()) == q1 * f // 2
    assert all((-p * e) % n != e for e in units)
    assert (p + 1) % n != 0
    res = {x % p for x in r.values()}
    cov = not res & {1, 2}
    cov3 = not res & {1, 2, 3}
    if 0 in res:
        assert p < n and 1 in res, (p, n)
    assert cov == (p > 2 * n), (p, n)
    assert cov3 == (p > 3 * n), (p, n)
    return cov, cov3


def law(name, cases):
    tot = len(cases)
    cov = [(d, p, n) for d, p, n, c, c3 in cases if c]
    cov3 = sum(1 for *_, c3 in cases if c3)
    print(f"{name}: {tot} (d, p, n), covered {len(cov)}, by Theorem 4 alone {cov3}")
    by_n = {}
    for d, p, n in cov:
        by_n.setdefault(n, set()).add(p)
    for n in sorted(by_n):
        ps = sorted(by_n[n])
        print(f"  n = {n}: p = {', '.join(map(str, ps))}")


def main():
    l59, l60, l61 = [], [], []
    for p in range(5, 250):
        if not isprime(p):
            continue
        q1 = p * p - 1
        for d in DS:
            if not inert(d, p):
                continue
            w = v2(q1)
            if p >= 11 and w <= 6 and 2 ** w < q1:
                l59.append((d, p, 2 ** w) + case(p, 2 ** w))
            if p < 150:
                for n in (8, 16, 24, 32, 40, 48):
                    if n < q1 and q1 % n == 0 and (q1 // n) % 2 == 1:
                        c = case(p, n)
                        l61.append((d, p, n) + c)
                        if n in (24, 40, 48):
                            l60.append((d, p, n) + c)
    law("(59), 11 <= p < 250, w <= 6", l59)
    law("(60), n = 24, 40, 48, p < 150", l60)
    law("(61), n = 8, ..., 48, p < 150", l61)
    big = 0
    for p in range(5, 3000):
        if isprime(p):
            q1 = p * p - 1
            for n in range(8, q1, 8):
                if q1 % n == 0 and (q1 // n) % 2 == 1 and n < 4 * p:
                    case(p, n)
                    big += 1
    print(f"all identities and both coverage criteria hold at {big} further (p, n) with p < 3000 and n < 4p")


if __name__ == "__main__":
    main()
