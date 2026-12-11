"""Weierstrass ℘, ℘' for the lattice Z + Zτ via Jacobi θ_1 (mpmath), and t = −2℘/℘'."""

import mpmath as mp


def E2(tau):
    q = mp.e ** (2j * mp.pi * tau)
    return 1 - 24 * mp.nsum(lambda n: n * q**n / (1 - q**n), [1, mp.inf])


def wp(z, tau):
    # reduce z mod lattice
    v = z.imag / tau.imag
    z = z - mp.floor(v) * tau
    z = z - mp.floor(z.real) if False else z
    u = (z - (z.imag / tau.imag) * tau).real
    z = z - mp.floor(u)
    qn = mp.e ** (1j * mp.pi * tau)
    w = mp.pi * z

    def th(d):
        return mp.jtheta(1, w, qn, d)

    t0, t1, t2, t3 = th(0), th(1), th(2), th(3)
    l1 = t1 / t0
    l2 = t2 / t0 - l1**2
    l3 = t3 / t0 - 3 * t2 * t1 / t0**2 + 2 * l1**3 * 1  # ℓ'' = θ'''/θ - 3θ''θ'/θ² + 2(θ'/θ)³
    eta1 = mp.pi**2 * E2(tau) / 3
    P = -eta1 - mp.pi**2 * l2
    dP = -(mp.pi**3) * l3
    return P, dP


def t_par(z, tau):
    P, dP = wp(z, tau)
    return -2 * P / dP


if __name__ == "__main__":
    mp.mp.dps = 40
    tau = mp.mpc(0, 0.5)
    z = mp.mpc(0.13, 0.11)
    P, dP = wp(z, tau)
    q = mp.e ** (2j * mp.pi * tau)
    E4 = 1 + 240 * mp.nsum(lambda n: n**3 * q**n / (1 - q**n), [1, mp.inf])
    E6 = 1 - 504 * mp.nsum(lambda n: n**5 * q**n / (1 - q**n), [1, mp.inf])
    g2 = 4 * mp.pi**4 / 3 * E4
    g3 = 8 * mp.pi**6 / 27 * E6
    print("dP^2 - (4P^3 - g2 P - g3) =", mp.nstr(dP**2 - (4 * P**3 - g2 * P - g3), 5))


def reduce_tau(tau):
    """γ' ∈ SL2(Z) with τ'' = γ'τ in the fundamental domain; returns τ'', and γ = γ'^{-1} = [[a,b],[c,d]] (τ = γτ'')"""
    a, b, c, d = 1, 0, 0, 1  # accumulated γ' = [[a,b],[c,d]]
    t = tau
    for _ in range(10000):
        n = mp.nint(t.real)
        t = t - n
        a, b = a - n * c, b - n * d
        if abs(t) >= 1 - mp.mpf(10) ** -30:
            break
        t = -1 / t
        a, b, c, d = -c, -d, a, b
    # γ'=[[a,b],[c,d]], inverse = [[d,-b],[-c,a]]
    return t, (int(d), int(-b), int(-c), int(a))


def t_lattice(z, tau):
    t2, (a, b, c, d) = reduce_tau(tau)
    j = c * t2 + d
    return t_par(j * z, t2) / j
