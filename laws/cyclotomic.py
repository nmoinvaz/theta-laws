"""Laws (201) and (202): the products ϑ_ψ·ϑ_ψ̄ of laws (197)–(200), over ε·Q, lie in Z[ζ_m + ζ_m⁻¹], and at a prime n
they are the character sums of one integer function on (Z/n)^×.

At values v_h, h ∈ (Z/m)^×, of the characters ψ^h, β_h = v_h·v_(−h)/(ε·Q) is in Z[ζ_m]⁺ with σ_h(β_1) = β_h when
β_h = P(ζ_m^h) for one P = c_0 + Σ_k c_k·(x^k + x^(−k)) with integer c_k, k below φ(m)/2: the c_k are solved from
the φ(m)/2 conjugates. The controls solve them with the conjugates in an order that no σ_h gives, and at ε = i with
σ_h(ε) = χ₋₄(h)·i, as if ε were the i of Q(ζ_m).
"""

import math

import numpy as np

TOP_DEGREE = 12
TOP_BETA = 1e7


def coordinates(vals, hs, m):
    """the c_k with vals[i] = c_0 + Σ_k c_k·2cos(2πk·hs[i]/m)"""
    a = np.array([[1.0] + [2 * math.cos(2 * math.pi * k * h / m) for k in range(1, len(hs))] for h in hs])
    return np.linalg.solve(a, np.array(vals))


def integral(cs):
    return all(abs(x - round(x)) < 1e-4 + 1e-9 * abs(x) for x in cs)


def scrambled(hs, m):
    """an order of hs that is not h ↦ ±g·h for any g, or None"""
    shifts = [hs[1:] + hs[:1], [hs[1], hs[0]] + hs[2:], hs[::-1]]
    units = [g for g in range(1, m) if math.gcd(g, m) == 1]
    for perm in shifts:
        if not any(all(q in (h * g % m, -h * g % m) for h, q in zip(hs, perm)) for g in units):
            return perm
    return None


def pairs(c, key, hv, m, q, eps=1, alt_eps=None):
    """count (201) at the values hv[h], h ∈ (Z/m)^×, with the scrambled conjugates and alt_eps as controls"""
    hs = sorted(h for h in hv if 2 * h < m)
    beta = [hv[h] * hv[m - h] / (eps * q) for h in hs]
    if any(abs(v) < 1e-9 for v in beta):
        return
    c[key + ("201 n",)] += 1
    real = all(abs(v.imag) < 1e-6 * abs(v) for v in beta)
    c[key + ("201 real",)] += real
    if alt_eps is not None and alt_eps != eps:
        c[key + ("201 ε n",)] += 1
        c[key + ("201 ε",)] += all(abs((v * eps / alt_eps).imag) < 1e-6 * abs(v) for v in beta)
    if not real:
        return
    re = [v.real for v in beta]
    if max(abs(v) for v in re) > TOP_BETA or len(hs) > TOP_DEGREE:
        return
    c[key + ("201 tested",)] += 1
    c[key + ("201",)] += integral(coordinates(re, hs, m))
    if eps != 1:
        twisted = [(v / (1 if h % 4 == 1 else -1)).real for v, h in zip(beta, hs)]
        c[key + ("201 σ(ε) n",)] += 1
        c[key + ("201 σ(ε)",)] += integral(coordinates(twisted, hs, m))
    perm = scrambled(hs, m) if len(hs) > 2 else None
    if perm:
        c[key + ("201 scrambled n",)] += 1
        c[key + ("201 scrambled",)] += integral(coordinates(re, perm, m))


def ring(c, key, beta, p, par):
    """count (202) at a prime p from beta[j], the β of χ^j with χ(g) = e(1/(p − 1)) at the root g of the grid:
    e at g^i is (2/(p − 1))·Σ_j e(−ij/(p − 1))·beta[j] over the j of parity par; at par = 0 only e − e(1) is tested"""
    c[key + ("202 n",)] += 1
    for tag, vals in (("", beta), ("|β| ", [abs(v) for v in beta])):
        v = np.array([vals[j] if j % 2 == par else 0 for j in range(p - 1)], dtype=complex)
        e = np.fft.fft(v) / ((p - 1) / 2)
        if par == 0:
            e = e - e[0]
        if np.max(np.abs(e.imag)) > 1e-5 or np.max(np.abs(e.real - np.round(e.real))) > 1e-4:
            continue
        c[key + (tag + "202",)] += 1
        if tag:
            continue
        r = np.round(e.real).astype(int)
        top = int(np.max(np.abs(r)))
        c[key + (f"202 max {top}",)] += 1
        c[key + ("202 even",)] += bool(np.all(r % 2 == 0))
        c[key + ("202 at 1",)] += par == 1 and abs(r[0]) == top


def ring_report(t):
    """one line on (202) from the counts t"""
    tops = sorted((int(k.split()[-1]), v) for k, v in t.items() if k.startswith("202 max"))
    tops = ", ".join(f"{k} at {v}" for k, v in tops)
    return (f"(202): e integral at {t['202']} of {t['202 n']} primes and b, every e_g even at {t['202 even']}; "
            f"max |e_g|: {tops}; |e_1| the max at {t['202 at 1']}; control |β| for β {t['|β| 202']} of {t['202 n']}")


def report(t):
    """one line on (201) from the counts t"""
    s = (f"(201): β real at {t['201 real']} of {t['201 n']}; in Z[ζ_m]⁺ at {t['201']} of the {t['201 tested']} with "
         f"φ(m)/2 ≤ {TOP_DEGREE} and β < 10⁷; scrambled conjugates {t['201 scrambled']} of {t['201 scrambled n']}")
    if t["201 ε n"]:
        s += f"; ε by the parity of ψ real at {t['201 ε']} of {t['201 ε n']}"
    if t["201 σ(ε) n"]:
        s += f"; σ_h(ε) = χ₋₄(h)·ε {t['201 σ(ε)']} of {t['201 σ(ε) n']}"
    return s
