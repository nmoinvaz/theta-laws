import json, sys
recs=[json.loads(l) for l in open(sys.argv[1])]
tot=ok=0
for r in recs:
    al=r["alphas"]
    if not al or not r.get("halves"): print(r["d"],r["q"],"skip"); continue
    if any("error" in h for h in r["halves"]):
        print(r["d"],r["q"],"DEGENERATE",r["halves"],"kappa",r["kappa"],r["ei"]); continue
    res=[]
    for h in r["halves"]:
        # aligned primes: index with eps=+1
        i1=h["e1"].index(1) if 1 in h["e1"] else None
        i2=h["e2"].index(1) if 1 in h["e2"] else None
        vals=set()
        for a in al:
            vals.add(a["l1"][i1]^a["l2q"][i2]^a["linf"][0]^a["l2"][0]^(1-h["in2E"]))
        res.append((h["in2E"],i1,i2,vals))
    pred=[list(v[3])[0] if len(v[3])==1 else None for v in res]
    print(r["d"],r["q"],"q%4",r["q"]%4,"kappa",r["kappa"],"pred per half",pred,"in2E",[v[0] for v in res], "triv",r["triv"])
    for p in pred:
        tot+=1; ok+= p==r["kappa"]
print(ok,tot)
