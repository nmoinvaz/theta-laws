from base import *
mp.mp.dps = 60
w = mp.e ** (2j * mp.pi / 3)
q = mp.e ** (2j * mp.pi * w)
def sigma(n, k): return sum(d ** k for d in range(1, n + 1) if n % d == 0)
E6 = 1 - 504 * sum(sigma(n, 5) * q ** n for n in range(1, 60))
E4 = 1 + 240 * sum(sigma(n, 3) * q ** n for n in range(1, 60))
print("E4(w)", mp.nstr(E4, 8), "E6(w)", mp.nstr(E6, 20))
g3 = (2 * mp.pi) ** 6 * E6 / 216
G = mp.gamma(mp.mpf(1) / 3)
rho3 = -G ** 18 / (2 ** 15 * mp.pi ** 12)
# model Y^2 = 4X^3 - 1 :  lambda^6 = g3 ; omega_0 = lambda dz ;  rho_alg = rho (2 pi i / lambda)^2
r3 = rho3 * (2j * mp.pi) ** 6 / g3
print("rho_alg^3 =", mp.nstr(r3, 30), mp.identify(r3.real))
# E6 in the model
print("E6(E,dX/Y) = (2 pi i/lambda)^6 E6(w) =", mp.nstr((2j * mp.pi) ** 6 * E6 / g3, 20))
print("E6/G^18*pi^12", mp.nstr(E6 / G ** 18 * mp.pi ** 12, 30))
