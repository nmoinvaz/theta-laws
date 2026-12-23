import json, sys
recs=[json.loads(l) for l in open(sys.argv[1])]
for r in recs:
    al=r["alphas"]
    if not al: print(r["d"],r["q"],"no alpha"); continue
    S={}
    for i1 in range(2):
        for i2 in range(2):
            vals={a["l1"][i1]^a["l2q"][i2]^a["linf"][0]^a["l2"][0] for a in al}
            vals2={a["l1"][i1]^a["l2q"][i2]^a["linf"][-1]^a["l2"][-1] for a in al}
            S[(i1,i2)]=(vals, vals2)
    const=all(len(v[0])==1 and v[0]==v[1] for v in S.values())
    s00=list(S[(0,0)][0])[0] if len(S[(0,0)][0])==1 else None
    s01=list(S[(0,1)][0])[0] if len(S[(0,1)][0])==1 else None
    ei=r["ei"]
    print(r["d"],r["q"],"q%8",r["q"]%8,"a",ei["a"],"ordexp",ei["ordexp"],"kappa",r["kappa"],"S00",s00,"S01",s01,"const",const,
          "th00",None if s00 is None else r["kappa"]^s00,"th01",None if s01 is None else r["kappa"]^s01, "triv",r["triv"],r.get("x_triv"))
