import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/work")
from combo import *
d, qmax = int(sys.argv[1]), int(sys.argv[2])
qs, ks, G = build(d, qmax)
mj = json.load(open(f"/home/sprite/w20/work/mut_{d}.json"))
M = {q: m for q, m in zip(mj["qs"], mj["mut"])}
qs = [q for q in qs if q in M]
y = [ks[q] for q in qs]
def test(name, fn):
    rows = [fn(q) + [1] for q in qs]
    print(d, len(qs), name, "nfeat", len(rows[0]), f2_consistent(rows, y), flush=True)
test("mut12", lambda q: M[q])
test("mut12+q8+L", lambda q: M[q] + G["q8"][q] + G["Lq"][q])
test("mut12+symF+q8+L+lev", lambda q: M[q] + G["symF"][q] + G["q8"][q] + G["Lq"][q] + G["lev"][q])
test("mut12+symF+q16+L+lev+Q4", lambda q: M[q] + G["symF"][q] + G["q16"][q] + G["Lq"][q] + G["lev"][q] + G["Lq4"][q])
test("mut x (1,L) + ...", lambda q: M[q] + [m & l for m in M[q] for l in G["Lq"][q] + G["q8"][q]] + G["symF"][q] + G["q8"][q] + G["Lq"][q] + G["lev"][q])
