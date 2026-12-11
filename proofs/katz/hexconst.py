import mpmath as mp

mp.mp.dps = 50
g13 = mp.gamma(mp.mpf(1) / 3)
kap6 = -1j * mp.mpf(3) ** mp.mpf(4.5) * g13**18 / (mp.mpf(2) ** 12 * mp.pi**6)
kap = kap6 ** (mp.mpf(1) / 6)  # principal root, as in hexagon.py
t3 = mp.jtheta(3, 0, mp.e ** (-mp.pi * mp.sqrt(3)))
t4 = mp.jtheta(4, 0, mp.e ** (-mp.pi * mp.sqrt(3)))
print("kap", mp.nstr(kap, 20), "t3", mp.nstr(t3, 20), "t4", mp.nstr(t4, 20))
for name, R in (
    ("conj(kap)/(2πi θ3²)", mp.conj(kap) / (2j * mp.pi * t3**2)),
    ("kap/(2πi θ3²)", kap / (2j * mp.pi * t3**2)),
    ("conj(kap)/(2πi θ4²)", mp.conj(kap) / (2j * mp.pi * t4**2)),
    ("kap/(2πi θ4²)", kap / (2j * mp.pi * t4**2)),
):
    print(name, mp.nstr(R, 25), " |R|=", mp.nstr(abs(R), 20), " arg/(π/12)=", mp.nstr(mp.arg(R) / (mp.pi / 12), 15))
    for n in (2, 4, 6, 12):
        v = R**n
        print("    R^%d =" % n, mp.nstr(v, 25), mp.identify(v.real, ["sqrt(3)"]), mp.identify(v.imag, ["sqrt(3)"]))
