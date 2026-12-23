import json, sys
recs=[json.loads(l) for l in open(sys.argv[1])]
tot=ok=0
for r in recs:
    al=r["alphas"]
    if not al or not r.get("halves"): print(r["d"],r["q"],"skip"); continue
    if any("error" in h for h in r["halves"]):
        S00={a_["l1"][0]^a_["l2q"][0]^a_["linf"][0]^a_["l2"][0] for a_ in al}
        S01={a_["l1"][0]^a_["l2q"][1]^a_["linf"][0]^a_["l2"][0] for a_ in al}
        pr=[(list(S00)[0]^(1-h["in2E"])) for h in r["halves"]]
        print(r["d"],r["q"],"DEGENERATE q%4",r["q"]%4,"S00",S00,"S01",S01,"pred",pr,"kappa",r["kappa"])
        tot+=len(pr); ok+=sum(p==r["kappa"] for p in pr)
        continue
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
