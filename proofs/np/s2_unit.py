"""Step 2 hypothesis (ordinarity / normalization): phi_{p-1}(i/2) = E_{p-1}(i/2)/theta_3(i)^(2(p-1)) is a rational
p-adic unit.
tau_np = gamma_N (i/2) with gamma_N in Gamma_0(4) (law (2) at N = np) and phi_k = E_k/Theta^(2k) is a modular function
on Gamma_0(4), so
phi_{p-1}(tau_np) = phi_{p-1}(i/2) for every n; and with omega_0 = nu' 2 pi i dz, E_{p-1}(E, omega_0) =
(Theta^2(tau_np)/nu')^(p-1) phi = (s zeta_8)^(p-1) phi.
Checks: phi rational (continued fraction to dps/2 digits), v_p(phi) = 0.  Control: v_p of the numerator of E_{p-1}(i/2)
alone is meaningless, so the control is
phi' = E_{p-1}(i/2)/theta_3(i)^(2(p-1)) with the wrong weight exponent 2(p-3): not rational at all."""

from fractions import Fraction
import mpmath as mp
import cypari2
from base import pgood

pari = cypari2.Pari()
pari.allocatemem(10**9)
mp.mp.dps = 400
th3 = mp.pi ** mp.mpf(0.25) / mp.gamma(mp.mpf(3) / 4)
ok = ctl = tot = 0
out = []
for p in [q for q in range(5, 70) if pgood(q)]:
    k = p - 1
    x = pari.bernfrac(k)
    c = -mp.mpf(2 * k) / (mp.mpf(int(x.numerator())) / int(x.denominator()))
    q = mp.e ** (-mp.pi)  # e^(2 pi i tau), tau = i/2
    E = (
        1
        + c
        * mp.nsum(lambda j: sum(d ** (k - 1) for d in range(1, int(j) + 1) if int(j) % d == 0) * q ** int(j), [1, 900])
        if False
        else None
    )
    s = mp.mpf(0)
    for j in range(1, 900):
        s += mp.mpf(sum(d ** (k - 1) for d in range(1, j + 1) if j % d == 0)) * q**j
    E = 1 + c * s
    phi = E / th3 ** (2 * k)
    fr = Fraction(str(mp.nstr(phi, 380))).limit_denominator(10**100)
    good = abs(mp.mpf(fr.numerator) / fr.denominator - phi) < mp.mpf(10) ** -300
    phi2 = E / th3 ** (2 * (k - 2))
    fr2 = Fraction(str(mp.nstr(phi2, 380))).limit_denominator(10**100)
    good2 = abs(mp.mpf(fr2.numerator) / fr2.denominator - phi2) < mp.mpf(10) ** -300
    unit = good and fr.numerator % p != 0 and fr.denominator % p != 0
    tot += 1
    ok += good and unit
    ctl += good2
    out.append((p, good, fr.numerator % p != 0 if good else None))
ok2 = tot2 = 0
th4 = th3 / mp.mpf(2) ** mp.mpf(0.25)
for p in [q_ for q_ in range(5, 70) if pgood(q_)]:
    k = p - 1
    x = pari.bernfrac(k)
    c = -mp.mpf(2 * k) / (mp.mpf(int(x.numerator())) / int(x.denominator()))
    q = -(mp.e ** (-mp.pi))
    s_ = mp.mpf(0)
    for j in range(1, 900):
        s_ += mp.mpf(sum(d ** (k - 1) for d in range(1, j + 1) if j % d == 0)) * q**j
    phi = (1 + c * s_) / th4 ** (2 * k)
    fr = Fraction(str(mp.nstr(phi, 380))).limit_denominator(10**100)
    good = abs(mp.mpf(fr.numerator) / fr.denominator - phi) < mp.mpf(10) ** -300
    tot2 += 1
    ok2 += good and fr.numerator % p != 0 and fr.denominator % p != 0
print(f"phi_(p-1)((1+i)/2) = E_(p-1)/theta_4(i)^(2(p-1)) rational and a p-adic unit: {ok2} of {tot2}")
print(
    f"phi_(p-1)(i/2) rational and a p-adic unit: {ok} of {tot} primes p = 1 mod 4 below 70; control (wrong "
    f"exponent) rational: {ctl}"
)
print("first values:", [(p, g) for p, g, _ in out[:6]])
