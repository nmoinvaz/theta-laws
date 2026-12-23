import itertools
gl=[a for a in itertools.product(itertools.product((0,1),repeat=2),repeat=2) if (a[0][0]*a[1][1]-a[0][1]*a[1][0])%2==1]
I=((1,0),(0,1))
def mm(a,b): return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))%2 for j in range(2)) for i in range(2))
def mv(a,v): return tuple(sum(a[i][k]*v[k] for k in range(2))%2 for i in range(2))
def mo(a):
    n,b=1,a
    while b!=I: b,n=mm(b,a),n+1
    return n
G=[(v,a) for v in itertools.product((0,1),repeat=2) for a in gl]
one=((0,0),I)
def mul(g,h): return (tuple((x+y)%2 for x,y in zip(g[0],mv(g[1],h[0]))),mm(g[1],h[1]))
psi=lambda g:int(mo(g[1])==2)
q=lambda v:int(v!=(0,0))
e=lambda x,y:(x[0]*y[1]+x[1]*y[0])%2
for om in [a for a in gl if mo(a)==3]:
    m=tuple(tuple((I[i][j]+om[i][j])%2 for j in range(2)) for i in range(2))
    R=lambda g,h:(psi(g)*q(h[0])+e(mv(m,g[0]),mv(g[1],h[0])))%2
    R2=lambda g,h:(R(g,h)+psi(g)*psi(h))%2
    print("om",om)
    for name,r in (("R",R),("R+ss",R2)):
        found=[]
        for a in G:
            for b in G:
                if mul(a,b)==mul(b,a) and (r(a,b)+r(b,a))%2==1: found.append(("pair",a,b))
        for g in G:
            if mul(g,g)==one and (r(g,g)+r(one,one))%2==1: found.append(("sq",g))
        print(name,len(found),found[:2])

print("---- words")
from collections import Counter
def pw(g,n):
    r=one
    for _ in range(n): r=mul(r,g)
    return r
def order(g):
    n,b=1,g
    while b!=one: b,n=mul(b,g),n+1
    return n
inv=lambda g:next(h for h in G if mul(g,h)==one)
for d in (11,19,43,67,163):
  res=Counter(); inf=0
  for om in [a for a in gl if mo(a)==3]:
    m=tuple(tuple((I[i][j]+om[i][j])%2 for j in range(2)) for i in range(2))
    R=lambda g,h:(psi(g)*q(h[0])+e(mv(m,g[0]),mv(g[1],h[0])))%2
    lm=lambda x,y:(mul(x[0],y[0]),(x[1]+y[1]+R(x[0],y[0]))%2)
    def lp(x,n):
        r=(one,0)
        for _ in range(n): r=lm(r,x)
        return r
    li=lambda x:next((g,a) for g in G for a in (0,1) if lm(x,(g,a))==(one,0))
    for tau in [a for a in gl if mo(a)==2]:
        for gt in [g for g in G if g[1]==tau]:
            for gpp in [g for g in G if g[1] in (I,tau)]:
                if mul(mul(gpp,gt),inv(gpp))!=pw(gt,d): continue
                w=lm(lm(lm((gpp,0),(gt,0)),li((gpp,0))),li(lp((gt,0),d)))
                assert w[0]==one
                res[(order(gt),w[1])]+=1
        res["inf"]+=len([g for g in G if g[1]==tau and order(g)==2])
  print(d,dict(res))

print("---- mutant R+ss")
d=11
for variant in ("R+ss","rpsi only"):
  res=Counter()
  for om in [a for a in gl if mo(a)==3]:
    m=tuple(tuple((I[i][j]+om[i][j])%2 for j in range(2)) for i in range(2))
    R0=lambda g,h:(psi(g)*q(h[0])+e(mv(m,g[0]),mv(g[1],h[0])))%2
    R=(lambda g,h:(R0(g,h)+psi(g)*psi(h))%2) if variant=="R+ss" else (lambda g,h:psi(g)*q(h[0]))
    lm=lambda x,y:(mul(x[0],y[0]),(x[1]+y[1]+R(x[0],y[0]))%2)
    def lp(x,n):
        r=(one,0)
        for _ in range(n): r=lm(r,x)
        return r
    li=lambda x:next(((g,a) for g in G for a in (0,1) if lm(x,(g,a))==(one,0)),None)
    for tau in [a for a in gl if mo(a)==2]:
        for gt in [g for g in G if g[1]==tau]:
            for gpp in [g for g in G if g[1] in (I,tau)]:
                if mul(mul(gpp,gt),inv(gpp))!=pw(gt,d): continue
                w=lm(lm(lm((gpp,0),(gt,0)),li((gpp,0))),li(lp((gt,0),d)))
                res[(order(gt),w[1])]+=1
  print(variant,dict(res))
