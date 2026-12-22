import sys, pickle
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *
I1={(11,13):1,(19,13):3,(43,19):3,(67,11):1,(163,5):0}
SEL={(11,13):[1,2,3],(19,13):[3,4,5],(43,19):[3,4,5],(67,11):[1,4],(163,5):[0,1]}
def main():
    pari = cypari2.Pari(); pari.allocatemem(2*10**9)
    for (d,q),i1 in I1.items():
        E, a4, a6, Lpol = setup(pari, d)
        L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
        print(d,q,"i1",i1)
        for i in range(7):
            rnf = pari.rnfequation(L, pari("x") ** 2 - sel[i], 1)
            pol = pari.polredabs(rnf[0])
            print("   ", i, "pt-class" if i in SEL[(d,q)] else "", pol, pari.factor(pari.nfdisc(pol)).__str__().replace("\n"," "), "<-- i1" if i==i1 else "")
if __name__ == "__main__":
    main()
