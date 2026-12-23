import itertools
def mul(x,y): return ((x[0]*y[0]+x[1]*y[1])%8,(x[0]*y[1]+x[1]*y[0]+x[1]*y[1])%8)
R=[(a,b) for a in range(8) for b in range(8)]
U=[x for x in R if not(x[0]%2==0 and x[1]%2==0)]
S=sorted({mul(z,z) for z in R if z in U})
S2=sorted({mul(z,z) for z in R})
print(len(U),len(S),S, len(S2), [s for s in S2 if s not in U][:5])
reps=[]
for u in U:
    if not any(mul(u,r) in S for r in reps): reps.append(u)
print(len(reps),reps)
print("units ≡1 mod 4 not squares:",[u for u in U if u[0]%4==1 and u[1]%4==0 and u not in S])
# norm check unit <=> odd norm
for x in R:
    n=(x[0]*x[0]+x[0]*x[1]-x[1]*x[1])
    assert (n%2==1)==(x in U)
