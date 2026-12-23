import json, math
r = json.load(open("work/pr_2000.json")) + json.load(open("work/pr_12000.json"))
print(len(r))
bad = 0; both = 0; pos = 0; n = 0
for o in r:
    T = o["T"][0]; T5 = o["T5"][0]
    B1, B5 = o["B1"], o["B5"]
    if o["zero1"] or o["zero5"]: continue
    n += 1
    r1 = abs(B1 * B5 - T * 1) 
    r2 = abs(B1*B5 - T5)
    print(o["p"], round(B1,3), round(B5,3), round(T,3), round(T5,3), round(B1*B5,3)) if n < 30 else None
    if r1 > 1e-3 and r2 > 1e-3: bad += 1
print("n", n, "bad", bad)
