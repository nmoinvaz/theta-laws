import re, sys, ast
pat = re.compile(r"sweep (\S+), d = (\d+): (\d+) sets, r = (\{.*?\}); ordered pairs (\d+): α (\d+), none (\d+) .*?planes (\d+), with a good basis (\d+); dim Cl_S\(F_ξ\)\[2\] over the fields (\{.*?\}); certified (\d+) of (\d+) \((\d+) timed out, (\d+) not tried\); α needs Cl_S\[2\] elements (\d+), units (\d+); the place over q in place of w_b mispredicts (\d+)")
rows = []
for f in sys.argv[1:]:
    for ln in open(f).read().splitlines():
        m = pat.match(ln)
        if m:
            rows.append(m.groups())
order = {"255": 0, "256": 1, "259": 2, "262": 3, "259r4": 4, "262r4": 5}
rows.sort(key=lambda g: (order[g[0]], int(g[1])))
print("| family | $`d`$ | sets with $`r \\ge 2`$ | ordered pairs | $`\\alpha`$ | none ($`\\nu = \\nu' = 1`$) | planes, all with a basis |")
print("|---|---|---|---|---|---|---|")
for g in rows:
    fam, d, sets, r, pairs, al, none, pl, plg, cyc, cert, tot, to, nt, ncl, nun, wq = g
    r = ast.literal_eval(r)
    ns = sum(v for k, v in r.items() if k >= 2)
    print(f"| {fam} | {d} | {ns} | {pairs} | {al} | {none} | {pl} |")
print()
print("| family | $`d`$ | fields $`F_\\xi`$ | with $`\\mathrm{Cl}_S[2] \\ne 0`$ | largest 2-rank | certified of attempted | timed out | $`\\alpha`$ needs class part | $`\\alpha`$ needs units | place over $`q`$ mispredicts |")
print("|---|---|---|---|---|---|---|---|---|---|")
for g in rows:
    fam, d, sets, r, pairs, al, none, pl, plg, cyc, cert, tot, to, nt, ncl, nun, wq = g
    c = ast.literal_eval(cyc)
    nf = sum(c.values()); nz = sum(v for k, v in c.items() if k > 0); mx = max(c)
    att = int(tot) - int(nt)
    print(f"| {fam} | {d} | {nf} | {nz} | {mx} | {cert} of {att} | {to} | {ncl} of {al} | {nun} of {al} | {wq} of {pairs} |")
