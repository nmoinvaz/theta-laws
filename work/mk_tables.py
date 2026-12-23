import re, sys, collections
lines = open(sys.argv[1]).read().splitlines()
rows = []
for ln in lines:
    m = re.match(r"sweep (\S+), d = (\d+): (\d+) sets, r = (\{.*?\}); ordered pairs (\d+): α (\d+), none (\d+) .*?planes (\d+), with a good basis (\d+); dim Cl_S\(F_ξ\)\[2\] over the fields (\{.*?\}); certified (\d+) of (\d+) \((\d+) timed out, (\d+) not tried\); α needs Cl_S\[2\] elements (\d+), units (\d+); the place over q in place of w_b mispredicts (\d+)", ln)
    if m:
        rows.append(m.groups())
print("| family | $`d`$ | sets | $`r`$ | pairs | $`\\alpha`$ | none | planes | $`\\dim \\mathrm{Cl}_S[2]`$ of the fields | certified | needs class part | needs units | place $`q`$ mispredicts |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for g in rows:
    fam, d, sets, r, pairs, al, none, pl, plg, cyc, cert, tot, to, nt, ncl, nun, wq = g
    print(f"| {fam} | {d} | {sets} | {r} | {pairs} | {al} | {none} | {pl} (good {plg}) | {cyc} | {cert} of {tot} | {ncl} | {nun} | {wq} |")
