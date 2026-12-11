"""Dedekind eta at any z in H (mpmath), by reduction with eta(z+1)=e^{pi i/12} eta(z), eta(-1/z)=sqrt(-i z) eta(z)."""

import mpmath as mp

mp.mp.dps = 40


def eta(z):
    z = mp.mpc(z)
    if z.imag > 0.7 and abs(z.real) <= 0.5:
        q = mp.e ** (2j * mp.pi * z)
        prod = mp.mpf(1)
        n = 1
        while True:
            t = abs(q) ** n
            if t < mp.mpf(10) ** (-38):
                break
            prod *= 1 - q**n
            n += 1
        return mp.e ** (2j * mp.pi * z / 24) * prod
    n = int(mp.nint(z.real))
    zp = z - n
    if abs(zp) >= 1 - 1e-12 and zp.imag > 0.7:
        return mp.e ** (1j * mp.pi * n / 12) * eta(zp)
    if abs(zp) >= 1:
        return mp.e ** (1j * mp.pi * n / 12) * eta(zp)  # cannot happen for Im small unless |zp|>=1
    w = -1 / zp
    return mp.e ** (1j * mp.pi * n / 12) * mp.sqrt(-1j * w) * eta(w)
