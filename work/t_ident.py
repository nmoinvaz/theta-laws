import base
from base import *
mp.mp.dps = 80
w = mp.e ** (2j * mp.pi / 3)
vals = [eta_dk(w, k) for k in range(4)]
r3 = (dpow(vals, mp.mpf(1)/2, 3, w) / vals[0]).real / (-2)
print(r3)
rel = mp.pslq([mp.log(abs(r3)), mp.log(2), mp.log(3), mp.log(mp.pi), mp.log(mp.gamma(mp.mpf(1)/3))], tol=mp.mpf(10)**-60, maxcoeff=5000, maxsteps=10**6)
print(rel)
