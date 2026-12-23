import sys
sys.path.insert(0, "/home/sprite/w20/laws")
import cypari2
from inert_weighted import CURVES
pari = cypari2.Pari(); pari.allocatemem(10**9)
E = pari.ellinit(CURVES[11])
for q in (13, 19, 29):
    m = q if q % 4 == 3 else 4 * q
    T = pari.ellinit(pari.elltwist(E, -m))
    print(q, pari.elllocalred(T, q), pari.elllocalred(E, q)[:4], pari.elltamagawa(T)[1] if False else "")
