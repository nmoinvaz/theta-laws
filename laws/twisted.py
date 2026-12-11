"""Taylor coefficients of the twisted thetas θ(τ) and θ(τ + ½) at the CM point τ_n, exactly.

With θ(τ) = Σ (k/n) e^(2πik²τ), τ_n = (b + i)/(2n²) and ∂ the Maass–Shimura derivative of weight ½,

    E⁺_m(n) = −2·∂^m θ(τ_n) / ((i/π_n)₄ · θ₃(i) · P_n · (2θ₃(i)⁴)^m)
    E⁻_m(n) = −2·∂^m θ(τ_n + ½) / ((−2/π_n)₄ · θ₄(i) · P_n · (2θ₃(i)⁴)^m)

so that E⁺_0 = A − 2B and E⁻_0 = C − 2D by law (3), and E^±_m(1) = −2·T_θ₃(i), −2·T_θ₄(i). The values 16^m·E^±_m(n)
are Gaussian integers. sequences() computes ∂^m from D^j = ((1/2πi) d/dτ)^j of the q-series at high precision
and rounds; it raises if any value is not within 10^−20 of Z[i].
"""

import math

from mpmath import binomial, exp, gamma, log10, mp, mpc, mpf, nint, pi, rf, sqrt

from common import jacobi
from square import ggcd, primary, product, quartic, tunnell


def sequences(n, top, dps=None, b=None):
    """b, π_n, and 16^m·E⁺_m(n), 16^m·E⁻_m(n) for m = 0..top as (re, im) integer pairs; b is the least even root of
    b² ≡ −1 mod n² unless given"""
    mp.dps = dps or int(300 + 4 * top * math.log10(max(n, 2) ** 2))
    if b is None:
        b = next(b for b in range(0, 2 * n * n, 2) if (b * b + 1) % (n * n) == 0)
    pi_n = primary(ggcd((b, -1), (n, 0))) if n > 1 else (1, 0)
    z0 = mpc(b, 1) / (n * n)                                     # 2τ_n, the variable of θ₃(z) = Σ e^(πik²z)
    terms = int(math.isqrt(int((mp.dps * 2.31 + 6 * top * math.log10(top + 2)) * n * n / math.pi))) + 60
    plus, minus = [mpc(0)] * (top + 1), [mpc(0)] * (top + 1)
    for k in range(1, terms):
        c = jacobi(k, n)
        if c == 0:
            continue
        t, h, sg = 2 * c * exp(pi * 1j * k * k * z0), mpf(k * k) / 2, -1 if k % 2 else 1
        for j in range(top + 1):
            plus[j] += t
            minus[j] += sg * t
            t *= h
    if n == 1:
        plus[0] += 1
        minus[0] += 1
    th3 = pi ** mpf(0.25) / gamma(mpf(3) / 4)
    th4 = th3 / mpf(2) ** mpf(0.25)
    p_n = sqrt(mpc(*pi_n))                                      # P_n = ±√π_n (law 1); the sign from the product
    if n > 1 and abs(complex(p_n) - product(n, pi_n)) > 1e-6:
        p_n = -p_n
    u_plus = 1j ** quartic(lambda i: i, pi_n, n) if n > 1 else 1
    u_minus = 1j ** quartic(lambda i: -2, pi_n, n) if n > 1 else 1
    y, w = z0.imag, mpf(1) / 2
    out, worst = {"b": b, "pi": pi_n}, mpf(0)
    for name, d, unit, base in (("odd", plus, u_plus, th3), ("even", minus, u_minus, th4)):
        seq = []
        for m in range(top + 1):
            s = sum((-1) ** (m - j) * binomial(m, j) * rf(w + j, m - j) * (4 * pi * y) ** (j - m) * d[j]
                    for j in range(m + 1))                      # ∂^m in z = 2τ; the 2^m goes into (2θ₃⁴)^m
            x = -2 * s / (unit * p_n * base * th3 ** (4 * m)) * mpf(16) ** m
            re, im = int(nint(x.real)), int(nint(x.imag))
            worst = max(worst, abs(x - mpc(re, im)))
            if worst > mpf(10) ** -20:
                raise ArithmeticError(f"16^m·E_m({n}) at m = {m} is not in Z[i] to 20 digits: raise dps")
            seq.append((re, im))
        out[name] = seq
    a2b, c2d = tunnell(n) if n > 1 else (-2, -2)
    assert out["odd"][0] == (a2b, 0) and out["even"][0] == (c2d, 0), (n, out["odd"][0], out["even"][0])
    out["digits"] = -int(log10(worst + mpf(10) ** -mp.dps))          # digits to spare in the rounding
    return out
