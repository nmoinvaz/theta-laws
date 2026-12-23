import re, sys, collections
txt = open(sys.argv[1]).read().split("\n")
blocks = []; cur = None
for l in txt:
    if l.startswith("## uv"): cur = [l, []]; blocks.append(cur)
    elif cur and l and not l.startswith("## exit") and l != "ALLDONE": cur[1].append(l)
out = []
for head, lines in blocks:
    k = re.search(r"--k (\d)", head).group(1)
    ds = [l for l in lines if re.match(r"d = \d+: \d+ sets", l)]
    tot = collections.Counter()
    for l in ds:
        m = re.match(r"d = (\d+): (\d+) sets, (\d+) entries, (\d+) twists", l)
        tot["sets"] += int(m.group(2)); tot["entries"] += int(m.group(3)); tot["twists"] += int(m.group(4))
        m2 = re.search(r"all (\d+) solutions α: b_2 = parity at (\d+)", l)
        if m2: tot["alphas"] += int(m2.group(1)); tot["alphas_ok"] += int(m2.group(2))
        for key, pat in (("m1", r"'\(−1, α\)_𝔓 in place of \(−d, α\)_𝔓': (\d+)"), ("d", r"'\(d, α\)_𝔓 in place of \(−d, α\)_𝔓': (\d+)"), ("2", r"'\(2, α\)_𝔓 in place of \(−d, α\)_𝔓': (\d+)")):
            tot["ctl" + key] += int(re.search(pat, l).group(1))
        tot["b2one"] += int(re.search(r"b_2 = 1 at (\d+); α", l).group(1))
        tot["v2"] += int(re.search(r"together at (\d+) entries", l).group(1))
        tot["v2one"] += int(re.search(r"entries, b_2 = 1 at (\d+)", l).group(1))
    print("k =", k, dict(tot))
