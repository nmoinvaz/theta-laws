import sys, random
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF
import inert_256_fit as FIT
d = int(sys.argv[1])
c = KF.nwinit(d)
pari, Lb, en = c["pari"], c["Lb"], c["en"]
E, a4, a6, Lpol = FIT.setup(pari, d)
print("Lpol same:", str(Lpol) == str(en.Lpol), Lpol, en.Lpol)
w2 = [p for p in c["lprs"] if int(p[0]) == 2][0]
a0 = pari("t - 4")
m8 = c["lelts"][8]
print("(class 8, t-4)_{w2} =", int(pari.nfhilbert(Lb, m8, a0, w2)), " xiE class", c["xiEc"], "(xiE, t-4) =", int(pari.nfhilbert(Lb, c["xiE"], a0, w2)))
rng = random.Random(3)
for D in (1, 3, 5, 7, -1, -3, -5, -7):
    gens = FIT.local_image(pari, Lb, a4, a6, D, 2, rng)
    print("D", D, "line gens: symbols with t-4:", [int(pari.nfhilbert(Lb, g, a0, w2)) for g in gens],
          "with class 8:", [int(pari.nfhilbert(Lb, g, m8, w2)) for g in gens], "square?", [int(pari.nfislocalpower(Lb, w2, g, 2)) for g in gens])
