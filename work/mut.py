import itertools
V=list(itertools.product((0,1),repeat=3))
def act(g,v): return (v[1],v[0],v[2]) if g else v
def add(u,v): return tuple(a^b for a,b in zip(u,v))
def e(u,v): return sum(a*b for a,b in zip(u,v))%2
G=(0,1)
mul=lambda g,h:g^h
psi=lambda g:g
def run(cT,xp1,v,vp):
    c={0:(0,0,0),1:cT}
    xp={0:(0,0,0),1:xp1}   # xi'(false) varied below
    return c
res={}
for cT in V:
  c={0:(0,0,0),1:cT}
  dc=lambda g,h:add(add(c[g],act(g,c[h])),c[mul(g,h)])
  # xi from dc = psi cup xi: psi(g) g xi(h)
  xi={}
  ok=True
  for h in G:
    xi[h]=act(1,dc(1,h))
  if any(psi(g) and act(g,xi[h])!=dc(g,h) or (not psi(g) and dc(g,h)!=(0,0,0)) for g in G for h in G): continue
  for x0 in V:
   for x1 in V:
    xp={0:x0,1:x1}
    for v in V:
     for vp in V:
      dv=lambda h:add(act(h,v),v); dvp=lambda h:add(act(h,vp),vp)
      kap=lambda g:tuple(psi(g)*a for a in act(g,v))
      T={}
      def terms(g,h):
        gh=mul(g,h)
        beta=lambda z: e(v,xp[z])^e(xi[z],act(z,vp))^e(v,dvp(z))
        return {
         'psi_v_xi':psi(g)*e(v,xp[h]),
         'psi_xi_v':psi(g)*e(xi[h],act(h,vp)),
         'psi_v_dv':psi(g)*e(v,dvp(h)),
         'kap_xi':e(kap(g),act(g,xp[h])),
         'c_dv':e(c[g],act(g,dvp(h))),
         'kap_dv':e(kap(g),act(g,dvp(h))),
         'D':(lambda z:e(add(c[z],kap(z)),act(z,vp)))(g)^(lambda z:e(add(c[z],kap(z)),act(z,vp)))(h)^(lambda z:e(add(c[z],kap(z)),act(z,vp)))(gh),
         'D_noK':(lambda z:e(c[z],act(z,vp)))(g)^(lambda z:e(c[z],act(z,vp)))(h)^(lambda z:e(c[z],act(z,vp)))(gh),
         'D_c_dv_only':e(c[g],act(g,dvp(h))),
        }
      full=lambda t:t['psi_v_xi']^t['psi_xi_v']^t['psi_v_dv']^t['kap_xi']^t['c_dv']^t['kap_dv']
      allT={(g,h):terms(g,h) for g in G for h in G}
      assert all(full(t)==t['D'] for t in allT.values()),(cT,x0,x1,v,vp)
      for drop in ['psi_v_xi','psi_xi_v','psi_v_dv','kap_xi','c_dv','kap_dv']:
        if any(full(t)^t[drop]!=t['D'] for t in allT.values()): res.setdefault('drop '+drop,[]).append((cT,x0,x1,v,vp))
      if any(full(t)!=t['D_noK'] for t in allT.values()): res.setdefault('conclusion without kappa v',[]).append((cT,x0,x1,v,vp))
      if any(t['D']!=t['D_c_dv_only'] for t in allT.values()): res.setdefault('D = c dv only',[]).append((cT,x0,x1,v,vp))
for k,l in res.items(): print(k,len(l),l[0])
# common witness
sets=[set(l) for l in res.values()]
print(len(res), len(set.intersection(*sets)) if sets else 0, list(set.intersection(*sets))[:3])
