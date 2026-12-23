import sys, itertools
sys.path.insert(0, "/home/sprite/w20/work")
from combo import *
d, qmax = int(sys.argv[1]), int(sys.argv[2])
qs, ks, G = build(d, qmax)
y = [ks[q] for q in qs]
def rowsfor(fn):
    return [fn(q) + [1] for q in qs]
def indep(rows):
    return len(rows[0])
def test(name, fn):
    rows = rowsfor(fn)
    print(d, len(qs), name, "nfeat", len(rows[0]), f2_consistent(rows, y), flush=True)
Lb = lambda q: G["Lq"][q]
Fb = lambda q: G["symF"][q]
lev = lambda q: G["lev"][q]
q8 = lambda q: G["q8"][q]
Q4 = lambda q: G["Lq4"][q]
test("F x (1,L) + L + lev + q8 + Q4", lambda q: [f & l for f in Fb(q) for l in Lb(q)] + Fb(q) + Lb(q) + lev(q) + q8(q) + Q4(q))
test("F x (1,L,lev,q8) + ...", lambda q: [f & l for f in Fb(q) for l in Lb(q) + lev(q) + q8(q)] + Fb(q) + Lb(q) + lev(q) + q8(q) + Q4(q))
test("F quadratic only (all pairs F) + L + q8", lambda q: [a & b for a, b in itertools.combinations(Fb(q), 2)] + Fb(q) + Lb(q) + q8(q))
