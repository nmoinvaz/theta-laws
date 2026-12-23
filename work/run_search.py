import sys, os, glob
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import search, feat
files = sorted(glob.glob(os.path.expanduser("~/w53/work/pr_*.json")))
data = feat.load(files)
FIT = int(sys.argv[1])
for a in (1, 5):
    da = [d for d in data if d["a"] == a]
    for tname, tgt in (("sign B", lambda d: int(d["B"] < 0)), ("s = sign*nat", lambda d: int(d["B"] < 0) ^ int(feat.nat(abs(d["B"])) < 0))):
        for emb in (0, 1):
            r = search.run(da, tgt, emb, f"a={a} {tname} emb={emb}", FIT)
            print(r["label"], "nfit", r["nfit"], "nhold", r["nhold"], "nfeat", r["nfeat"], "linear", r["linear"])
            for b in r["best"]: print("   ", b)
