import pickle, collections, cypari2, glob
pari = cypari2.Pari()
CUR = {11: [0,-1,1,-7,10], 19: [0,0,1,-38,90], 43: [0,0,1,-860,9707], 67: [0,0,1,-7370,243528], 163: [0,0,1,-2174420,1234136692]}
for d in (11, 19, 43, 67, 163):
    E = pari.ellinit(CUR[d])
    res = pickle.load(open(glob.glob(f"explore_{d}_3_4000.pkl")[0], "rb"))
    tab = collections.defaultdict(collections.Counter)
    for m, cl, I, s, r1, r2, ss in res:
        if I + s != 1: continue
        n = m if m % 2 else m // 4
        for p in pari.factor(n)[0]:
            p = int(p)
            sp = (int(pari.kronecker(-d, p)) == -1) or (int(pari.ellap(E, p)) % 2 == 0)
            if sp: q = p
        tab[(q, cl, "I" if I else "s")][(r2 + ss, ss)] += 1
    print("== d", d)
    for k in sorted(tab, key=lambda k: (k[0], str(k[1]))):
        c = tab[k]
        Cs = {a for a, b in c}
        flag = "  <== C const 2, s varies" if Cs == {2} and len({b for a, b in c}) > 1 else ""
        if flag or len(Cs) == 1 and sum(c.values()) >= 6: print(k, dict(c), flag)
