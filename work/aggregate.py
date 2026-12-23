import re, sys, ast, glob
from collections import Counter, defaultdict

def parse(path):
    sets = []
    summ = []
    bsd = []
    for line in open(path):
        m = re.match(r"\s+d = (\d+), T = \(([\d, ]+)\): r = (\d), v = (\d), w = (\w+), .*?(\d+) twists n ≤ (\d+), m ≤ (\d+), ≥ (\d+) per class; s hist (\{.*?\}), ellrank\(F\) fallbacks (\d+);", line)
        if m:
            d, T, r, v, w, tw, nmax, maxm, small, hist, fb = m.groups()
            cm = re.search(r"cases (\{.*?\}), bases", line)
            cases = ast.literal_eval(cm.group(1)) if cm else {}
            ct = re.search(r"controls fail (\{.*?\});", line)
            ctl = ast.literal_eval(ct.group(1)) if ct else {}
            mu = re.search(r"mutants: no τ at (\d+), degree-2 parity at (\d+), flipped base (\w+)", line)
            hl = re.search(r"b₂ = Hilbert at (\d+) of (\d+)", line)
            b2 = re.search(r"least #B2 over bases (\[.*?\])", line)
            nl = re.search(r"law at (\d+) twists of the others failures (\d+)", line)
            sec = re.search(r"; (\d+) s$", line.strip())
            sets.append(dict(d=int(d), T=tuple(int(x) for x in T.split(",")), r=int(r), v=int(v), w=None if w == "None" else int(w),
                             tw=int(tw), nmax=int(nmax), maxm=int(maxm), small=int(small), hist=ast.literal_eval(hist), fb=int(fb),
                             cases=cases, ctl=ctl, notau=int(mu.group(1)), par2=int(mu.group(2)), base=mu.group(3) == "True",
                             hil=(int(hl.group(1)), int(hl.group(2))), b2=ast.literal_eval(b2.group(1)),
                             nother=int(nl.group(1)), lawfail=int(nl.group(2)), sec=int(sec.group(1)) if sec else 0,
                             second="a second solution of the norm equation True" in line, alphaprime="α·prime fails 1" in line))
        if re.match(r"d = \d+: bsd at", line):
            bsd.append(line.strip())
    return sets, bsd

if __name__ == "__main__":
    allsets = []
    for p in sorted(glob.glob(sys.argv[1])):
        s, b = parse(p)
        allsets += s
        print(p, len(s), b[:1])
    print(len(allsets))
