import sys, re, collections
for f in sys.argv[1:]:
    c = collections.Counter(); bad = []; mx=0
    for l in open(f):
        m = re.match(r'(\d+) count%2 (\d) R= (-?\d+) err (\S+) v2 (\S+)', l)
        if not m: continue
        mm, par, R, err, v = int(m[1]), int(m[2]), int(m[3]), float(m[4]), m[5]
        mx = max(mx, err)
        if err > 1e-8: bad.append(mm); continue
        v = None if v == 'None' else int(v)
        if par == 0: ok = (v == 3)
        else: ok = (R == 0) or (v is not None and v >= 5)
        c[(par, 'zero' if R == 0 else v, ok)] += 1
        if not ok: bad.append((mm, R, v))
    print(f, dict(c), "max err", mx, "violations", bad)
