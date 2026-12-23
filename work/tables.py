import sys, glob, re, ast
from collections import Counter, defaultdict
sys.path.insert(0, "work")
from aggregate import parse

def tables(pat, k):
    byd = defaultdict(list); bsd = {}
    for p in sorted(glob.glob(pat)):
        s, b = parse(p)
        for x in s: byd[x["d"]].append(x)
        for line in b:
            d = int(re.match(r"d = (\d+)", line).group(1))
            dd = ast.literal_eval(line[line.index("{"):])
            bsd.setdefault(d, Counter()).update(dd)
    print(f"| $`d`$ | sets $`r=2`$: $`v=0`$ / $`v=1`$ ($`w=1,2,3`$) | sets $`r=4`$ | twists | $`n`$ bound | least twists per class | $`s`$ at $`r=2`$: 0 / 2 | $`s`$ at $`r=4`$: 0 / 2 / 4 | `ellrank(F)` fallbacks | law failures |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    tot = Counter()
    for d in sorted(byd):
        L = byd[d]
        r2 = [x for x in L if x["r"] == 2]; r4 = [x for x in L if x["r"] == 4]
        v0 = sum(x["v"] == 0 for x in r2); v1 = [x for x in r2 if x["v"] == 1]
        ws = Counter(x["w"] for x in v1)
        h2 = Counter(); h4 = Counter()
        for x in r2: h2.update(x["hist"])
        for x in r4: h4.update(x["hist"])
        nm = sorted({x["nmax"] for x in L})
        print(f"| {d} | {len(r2)}: {v0} / {len(v1)} ({ws[1]}, {ws[2]}, {ws[3]}) | {len(r4)} | {sum(x['tw'] for x in L):,} | {', '.join(map(str,nm))} | {min(x['small'] for x in L)} | {h2[0]:,} / {h2[2]:,} | {h4[0]:,} / {h4[2]:,} / {h4[4]:,} | {sum(x['fb'] for x in L)} | {sum(x['lawfail'] for x in L)} |")
    print()
    print("| $`d`$ | constants | A split / inert | B1 split / inert | B2 split / inert | no $`\\tau`$ fails at | degree-2 parity fails at | $`b_2`$ = Hilbert | sets with $`r=2`$ and B2 forced | rule $`w \\ge 2`$ wrong at |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for d in sorted(byd):
        L = byd[d]; c = Counter()
        for x in L:
            for kk, v in x["cases"].items(): c[kk] += v
        r2 = [x for x in L if x["r"] == 2]
        forced = sum(x["b2"][0] for x in r2)
        wrong = sum(int(x["v"] == 1 and (x["w"] or 0) >= 2) != x["b2"][0] for x in r2)
        print(f"| {d} | {sum(c.values())} | {c[('A','split')]} / {c[('A','inert')]} | {c[('B1','split')]} / {c[('B1','inert')]} | {c[('B2','split')]} / {c[('B2','inert')]} | {sum(x['notau'] for x in L)} | {sum(x['par2'] for x in L)} | {sum(x['hil'][0] for x in L)} of {sum(x['hil'][1] for x in L)} | {forced} of {len(r2)} | {wrong} |")
    print()
    print("| $`d`$ | twists | $`s=r`$: exact $`v_2 = k+1+r`$ | control $`k+1`$ fails | $`s \\lt r`$, $`L \\ne 0`$: $`\\ge`$ holds | equality | control $`k+1+r`$ fails | $`s \\lt r`$, $`L = 0`$ |")
    print("|---|---|---|---|---|---|---|---|")
    for d in sorted(bsd):
        t = bsd[d]
        def g(a, b, c): return sum(v for (x, y, z), v in t.items() if x == a and (b is None or y == b) and z == c)
        print(f"| {d} | {g('s = r',None,'v₂(√(dm) L/Ω) = k + 1 + r') + g('s < r, L ≠ 0',None,'v₂ ≥ k + 1 + 2r − s') + g('s < r, L = 0',None,'')} | {g('s = r',None,'v₂(√(dm) L/Ω) = k + 1 + r')} | {g('s = r',None,'control v₂ = k + 1 fails')} | {g('s < r, L ≠ 0',None,'v₂ ≥ k + 1 + 2r − s')} | {g('s < r, L ≠ 0',None,'equality v₂ = k + 1 + 2r − s')} | {g('s < r, L ≠ 0',None,'control v₂ = k + 1 + r fails')} | {g('s < r, L = 0',None,'')} |")

if __name__ == "__main__":
    tables(sys.argv[1], int(sys.argv[2]))
