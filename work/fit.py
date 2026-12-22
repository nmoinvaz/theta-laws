"""Fit f(p) = symbol of beta in F(S,2) at the degree-3 primes of F over p. usage: fit.py d q X sel_i sel_j [extra primes...]
y(m) = [ellrank s == 2] for m = q p, 4 q p (p prime of the cell); then check composites."""
import sys, pickle, itertools, collections
import cypari2
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
d, q, X, i1, i2 = map(int, sys.argv[1:6]); extra = [int(x) for x in sys.argv[6:]]
CUR = {11: [0,-1,1,-7,10], 19: [0,0,1,-38,90], 43: [0,0,1,-860,9707], 67: [0,0,1,-7370,243528], 163: [0,0,1,-2174420,1234136692]}
E = pari.ellinit(CUR[d]); a4 = -27*int(E[9]); a6 = -54*int(E[10])
Lpol, sel = pickle.load(open(f"sel_{d}_{q}.pkl", "rb"))
Lb = pari.bnfinit(Lpol, 1)
xi1, xi2 = sel[i1], sel[i2]
rnf = pari.rnfequation(Lb, pari("x")**2 - xi1, 1)
Fb = pari.bnfinit(rnf[0], 1); Fpol = rnf[0]
Sp = sorted({2, d, q} | set(extra))
S = [pr for p in Sp for pr in pari.idealprimedec(Fb, p)]
su = pari.bnfsunit(Fb, S)
print("F class group", Fb.bnf_get_cyc(), "S-class group", su[4][1], "|S| =", len(S), "S primes", Sp)
basis = [pari.nfbasistoalg(Fb, u) for u in su[0]] + list(Fb.bnf_get_fu()) + [Fb.bnf_get_tu()[1]]
for gen, order in zip(Fb.bnf_get_gen(), Fb.bnf_get_cyc()):
    if int(order) % 2 == 0:
        basis.append(pari.nfbasistoalg(Fb, pari.bnfisprincipal(Fb, pari.idealpow(Fb, gen, int(order)))[1]))
basis = [pari.lift(pari.Mod(pari.lift(b) if pari.type(b) == "t_POLMOD" else b, Fpol)) for b in basis]
print("basis size", len(basis))
# products with square norm to Q: characters at many primes
def f2_kernel(rows):
    n, m = len(rows), len(rows[0]); M = [list(rows[i]) + [int(j == i) for j in range(n)] for i in range(n)]; r = 0
    for c in range(m):
        k = next((i for i in range(r, n) if M[i][c]), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]
        for i in range(n):
            if i != r and M[i][c]: M[i] = [x ^ y for x, y in zip(M[i], M[r])]
        r += 1
    return [row[m:] for row in M[r:]]
qs = [int(pari.nextprime(10**5 + 977*i)) for i in range(80)]
rows = []
for b in basis:
    nb = pari.norm(pari.Mod(b, Fpol)); nb = nb * pari.denominator(nb)**2
    rows.append([0 if pari.kronecker(int(nb), qq) == 1 else 1 for qq in qs])
ker = f2_kernel(rows)
els = []
for c in ker:
    e = pari(1)
    for ci, b in zip(c, basis):
        if ci: e = pari.lift(pari.Mod(e * b, Fpol))
    els.append(e)
print("products with square norm:", len(els))
data = pickle.load(open(f"fam_{d}_{q}_{X}.pkl", "rb"))
def ind(m_row): return int(m_row[4] == 2)
def sym(p):
    dec = [pr for pr in pari.idealprimedec(Fb, p) if int(pr[3]) == 3]
    if len(dec) != 2: return None
    out = []
    for pr in dec:
        mp = pari.nfmodprinit(Fb, pr)
        out.append([0 if pari.issquare(pari.nfmodpr(Fb, e, mp)) else 1 for e in els])
    return out
primes_rows = []
for m, fa, r1, r2, s in data:
    if len(fa) == 1 and fa[0] not in Sp:
        sy = sym(fa[0])
        if sy is None: continue
        primes_rows.append((m, fa[0], sy, int(s == 2)))
print("prime data:", len(primes_rows), " same symbol at both primes:", sum(sy[0] == sy[1] for _, _, sy, _ in primes_rows))
def solve(A, b):
    n = len(A[0]); A = [r[:] + [bb] for r, bb in zip(A, b)]; piv = []; r = 0
    for c in range(n):
        k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]
        for i in range(len(A)):
            if i != r and A[i][c]: A[i] = [x ^ y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
    if any(row[-1] and not any(row[:-1]) for row in A): return None, r
    x = [0]*n
    for i, c in enumerate(piv): x[c] = A[i][-1]
    return x, r
A = [[1] + sy[0] for _, _, sy, _ in primes_rows]; b = [y for *_, y in primes_rows]
x, rk = solve(A, b)
print("fit on", len(A), "primes: symbol matrix rank", rk, "solvable:", x is not None)
if x is None: sys.exit()
beta = pari(1)
for ci, e in zip(x[1:], els):
    if ci: beta = pari.lift(pari.Mod(beta * e, Fpol))
# check on composites
ok = tot = 0; bad = []
for m, fa, r1, r2, s in data:
    if len(fa) < 2 or any(p in Sp for p in fa): continue
    pred = x[0]
    good = True
    for p in fa:
        sy = sym(p)
        if sy is None: good = False; break
        pred ^= sum(c * t for c, t in zip(x[1:], sy[0])) % 2
    if not good: continue
    tot += 1; ok += pred == int(s == 2)
    if pred != int(s == 2): bad.append(m)
print(f"composites checked: {tot}, predicted y = kappa + sum of symbols correct: {ok}; bad {bad[:10]}")
pickle.dump((x, [str(e) for e in els], str(Fpol), str(beta)), open(f"fit_{d}_{q}.pkl", "wb"))
print("beta =", beta)
