import sys
sys.path.insert(0, '/home/sprite/w6/laws')
from inert_190_proof import COMBOS
d = int(sys.argv[1])
for cls, mult in ((1, 2), (-1, 4)):
    print(f"g{'+' if cls == 1 else '-'}: {mult} g = sum of coefficient * S over")
    for G, mu, v, c in COMBOS[d][cls]:
        print(f"  {int(c * mult):+d}  {G}  mu={tuple(mu)}  v={tuple(v)}")
