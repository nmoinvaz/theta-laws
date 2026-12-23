import sys, random, itertools
import cypari2
sys.path.insert(0, "laws")
from inert_261 import *
d = int(sys.argv[1])
pari = cypari2.Pari(); pari.allocatemem(10**9)
pool = inert_primes(pari, d, 100)
en = Engine(pari, d, pool)
rng = random.Random(5)
# lines at 2 for D with v_2(D) = 1, and unit classes
for D in (2, -2, 6, -6, 10, -10, 1, -1, 3, 5, 7):
    ln = local_image(pari, en.L, en.a4, en.a6, D, 2, rng)
    print(d, "D", D, "line at 2 equals that of E:", all(in_span(pari, en.L, en.line2, g, 2) for g in ln))
