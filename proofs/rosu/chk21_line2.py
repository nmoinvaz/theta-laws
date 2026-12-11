"""(21) line 2 squared: S'_p = (-3)^((p-19)/6) B_((p-1)/18)^2 / (((p-1)/3)!)^2 (mod p), a congruence between rational
integers.
Control: factorial in the numerator.  Also (15) squared for comparison: S_p = (-3)^((p-10)/3)... (2w+1)^(2(p-10)/3) =
(-3)^((p-10)/3)."""

import math
from base import primes, sums
import cubic

n = ok = okc = nz = 0
n15 = ok15 = ok15c = 0
for p in primes(6000):
    Rm, Rp, w1 = sums(p)
    S1 = round(abs(Rm) ** 2 / (27 * p ** (2 / 3)))
    S2 = round(abs(Rp) ** 2 / (27 * p ** (1 / 3)))
    f = math.factorial((p - 1) // 3) % p
    B2 = cubic.rvz_b((p - 1) // 18, p)
    B1 = cubic.rvz_b((p - 1) // 9, p)
    rhs = pow(-3, (p - 19) // 6, p) * B2 * B2 * pow(f * f, -1, p) % p
    rhsc = pow(-3, (p - 19) // 6, p) * B2 * B2 * f * f % p
    n += 1
    ok += (S2 - rhs) % p == 0
    okc += (S2 - rhsc) % p == 0
    r15 = pow(-3, (p - 10) // 3, p) * f * f * B1 * B1 % p
    ok15 += (S1 - r15) % p == 0
    ok15c += (S1 - pow(-3, (p - 10) // 3, p) * B1 * B1 * pow(f * f, -1, p)) % p == 0
print(f"p = 1 mod 9 below 6000: {n}")
print(f"(21.2) squared, S'_p = (-3)^((p-19)/6) B^2/(f!)^2 mod p: {ok}/{n}; factorial in numerator (control): {okc}/{n}")
print(
    f"(15) squared, S_p = (-3)^((p-10)/3) (f!)^2 B^2 mod p: {ok15}/{n}; factorial in denominator (control): {ok15c}/{n}"
)
