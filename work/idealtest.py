import json, glob, math, sys, itertools
import cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9)
nf = pari.nfinit("x^2-3")
rows = json.load(open("work/rows.json"))
# all primes with both B nonzero come from rows.json (p<12000)
ok = tot = 0; ok_b1 = 0; ok_either = 0; ok_gcd = 0
for p, x, y, B1, B5 in rows:
    T = pari(f"{x}+{y}*w") if False else pari(f"Mod({x}+{y}*x, x^2-3)")
    if x == 0 and y == 0: continue
    f = pari.idealfactor(nf, T)
    pr = [(f[0][k], int(f[1][k])) for k in range(len(f[0]))]
    divnorms = {1}
    for P, e in pr:
        nP = int(pari.idealnorm(nf, P))
        divnorms = {d * nP ** k for d in divnorms for k in range(e + 1)}
    tot += 1
    ok += abs(B5) in divnorms
    ok_b1 += abs(B1) in divnorms
print(tot, ok, ok_b1)
