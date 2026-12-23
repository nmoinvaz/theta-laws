import sys; sys.path.insert(0,"/home/sprite/w20/work")
from feat2 import *
pol, gens = Lsetup(11)
L = pari.bnfinit(pol,1)
for g in gens: print(g, pari.factor(pari.norm(pari.Mod(g,pol))))
