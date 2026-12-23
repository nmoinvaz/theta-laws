import sys
sys.path.insert(0, "/home/sprite/w29/laws")
import inert_kappa as IK
c = IK.init(11)
pari = c["pari"]; en = c["en"]
print(c["PE"], pari.denominator(c["PE"][0]))
import inert_261 as J
from inert_257 import inert_primes
print([q for q in inert_primes(pari, 11, 100) if J.in_2e(pari, 11, c["PE"], q)])
