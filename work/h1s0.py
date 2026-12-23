import sys, itertools
sys.path.insert(0, "/home/sprite/w23/laws")
import inert_262 as Q
import inert_local2 as LC
for d in Q.DS:
    en = Q.engine(d, 60)
    pari = en.pari
    L, Lpol = en.L, en.Lpol
    w = pari.idealprimedec(L, 2)[0]
    gens = en.gens[:5]
    res = []
    for m in range(1, 32):
        x = pari(1)
        for i in range(5):
            if m >> i & 1:
                x = pari.lift(pari.Mod(x * gens[i], Lpol))
        n = int(pari.norm(pari.Mod(x, Lpol)))
        if n < 0 or int(pari.issquare(n)) != 1:
            continue
        sq2 = int(pari.nfislocalpower(L, w, x, 2))
        dv = None if sq2 else int(pari.idealval(L, pari.rnfdisc(L, pari(f"x^2 - ({x})"))[0], w))
        dd = [int(pari.nfislocalpower(L, pr, x, 2)) for pr in pari.idealprimedec(L, d)]
        res.append((m, sq2, dv, dd))
    print(d, res)
print("valuations at primes over d for the classes with dval 2 at 2")
for d in (11, 43, 67, 163):
    en = Q.engine(d, 60)
    pari = en.pari
    L, Lpol = en.L, en.Lpol
    w = pari.idealprimedec(L, 2)[0]
    gens = en.gens[:5]
    for m in range(1, 32):
        x = pari(1)
        for i in range(5):
            if m >> i & 1:
                x = pari.lift(pari.Mod(x * gens[i], Lpol))
        n = int(pari.norm(pari.Mod(x, Lpol)))
        if n < 0 or int(pari.issquare(n)) != 1:
            continue
        if int(pari.nfislocalpower(L, w, x, 2)):
            continue
        dv = int(pari.idealval(L, pari.rnfdisc(L, pari(f"x^2 - ({x})"))[0], w))
        prs = pari.idealprimedec(L, d)
        print(d, m, "dval2", dv, [(int(p[2]), int(p[3]), int(pari.nfeltval(L, x, p)), int(pari.nfislocalpower(L, p, x / pari(d) ** int(pari.nfeltval(L, x, p)) if False else x, 2))) for p in prs])
