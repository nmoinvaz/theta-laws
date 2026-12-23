import sys, random
sys.path.insert(0, "/home/sprite/w25/work")
import exp_b1 as X
import inert_262 as Q, inert_259_kappa as K, inert_local2 as LL
en = Q.engine(19, 60); pari = en.pari; pari.setrand(1)
T=(13,); g=LL.group_info(en,T)
xs=[en.element(m,T) for m in g["G"]]
tab=K.class_table(pari,en.L,en.Lpol,xs,(2,)+tuple(T))
L,Lpol=en.L,en.Lpol
w=pari.idealprimedec(L,2)[0]
pi=pari.Mod(en.prime_gen(w),Lpol)
print("v(pi)",pari.nfeltval(L,pari.lift(pi),w))
xi=tab[1][0]; D=-1
theta=pari.Mod(pari("t"),Lpol)
rng=random.Random(1)
cnt=0
from collections import Counter
C=Counter()
for _ in range(200):
    b=pari.Mod(sum(rng.randint(-6,6)*theta**i for i in range(3)),Lpol)
    c=pari.Mod(xi,Lpol)*b*b+D
    if c==0: continue
    v=int(pari.nfeltval(L,pari.lift(c),w))
    sq=int(pari.nfislocalpower(L,w,pari.lift(c),2))
    C[(v,sq)]+=1
print(cnt)
print(C)
