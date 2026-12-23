import sys, os, json, math
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
from chk_comp import predict
from comp_an_lib import eta
from collections import Counter
c = Counter()
def eta3(B):
    v = 0
    while B % (3 ** (v + 1)) == 0: v += 1
    return 1 if (B // (-3) ** v) % 3 == 1 else -1
for f in ("work/comp_a.json", "work/comp_b.json", "work/comp_t.json"):
    for d in json.load(open(f)):
        pr = predict(d["ps"], d["ex"], d["w1"])
        c["n"] += 1; c["2adic"] += eta(d["B"]) == pr; c["3adic"] += eta3(d["B"]) == pr; c["3adic_neg"] += eta3(d["B"]) == -pr
print(c)
