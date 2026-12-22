import pickle
rows = pickle.load(open('/home/sprite/w6/work/counts_43.pkl','rb'))
out = pickle.load(open('/home/sprite/w6/work/gcomb_43.pkl','rb'))
lines = ["COMBOS = {", "    43: {"]
for cls in (1, -1):
    coef, g = out[cls]
    lines.append(f"        {cls}: [")
    for j, (G, mu, v, S) in enumerate(rows):
        if coef[j]:
            c = coef[j]
            lines.append(f"            ({G}, {tuple(mu)}, {tuple(v)}, Fraction({c.numerator}, {c.denominator})),")
    lines.append("        ],")
lines += ["    },", "}"]
open('/home/sprite/w6/work/combos43.txt','w').write("\n".join(lines)+"\n")
print(len("\n".join(lines)))
