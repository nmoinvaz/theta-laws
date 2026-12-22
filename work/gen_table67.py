import pickle
d = 67
rows = pickle.load(open(f'/home/sprite/w6/work/counts_{d}.pkl','rb'))
out = pickle.load(open(f'/home/sprite/w6/work/gcomb_{d}.pkl','rb'))
lines = [f"    {d}: {{"]
for cls in (1, -1):
    coef, g = out[cls]
    lines.append(f"        {cls}: [")
    for j, (G, mu, v, S) in enumerate(rows):
        if coef[j]:
            c = coef[j]
            lines.append(f"            ({G}, {tuple(mu)}, {tuple(v)}, Fraction({c.numerator}, {c.denominator})),")
    lines.append("        ],")
lines += ["    },"]
open(f'/home/sprite/w6/work/combos{d}.txt','w').write("\n".join(lines)+"\n")
print(len(lines), max(len(l) for l in lines))
