import re, sys
def blocks(fn):
    out = {}; cur = None
    for l in open(fn).read().split("\n"):
        if l.startswith("PARI stack"): continue
        if l.startswith("## "): cur = l; out[cur] = []
        elif cur is not None: out[cur].append(l)
    return out
def norm(l):
    l = re.sub(r"; \d+ s\b", "", l); l = re.sub(r"^total \d+ s$", "total", l); return l.rstrip()
new = blocks(sys.argv[1]); old = blocks(sys.argv[2])
for k, v in new.items():
    key = k
    if key not in old:
        print("NO OLD BLOCK", k); continue
    o = old[key]; a = [norm(x) for x in v if x]; b = [norm(x) for x in o if x]
    diffs = [(i, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y]
    print(k[-90:], "| lines new", len(a), "old", len(b), "| differing", len(diffs))
    for i, x, y in diffs[:5]:
        print("  line", i); print("   NEW", x[:600]); print("   OLD", y[:600])
