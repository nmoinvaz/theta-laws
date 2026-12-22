import re, math
def sci(x):
    if x < 1e-12:
        return "< 10^{-12}"
    e = math.floor(math.log10(x))
    return f"{x / 10 ** e:.0f} \\cdot 10^{{{e}}}"
rows = []
for name, d, q in (("11", 11, 7), ("19", 19, 3), ("19_q31", 19, 31), ("43", 43, 7), ("67", 67, 7), ("163", 163, 7)):
    t = open(f"results/inert_190_level_{name}.txt").read()
    nf = re.search(r"(\d+) forms: level of K₀ = (\d+) = (\d+)·(\d+)", t)
    cls = int(re.search(r"all (\d+) classes", t).group(1))
    vals = [(float(a), float(b)) for a, b in re.findall(r"  ω: .*= ([-+0-9.]+)([-+][0-9.]+)j", t)]
    dev = max(abs(a - 1) + abs(b) for a, b in vals)
    ctl = []
    for kind in ("one sign changed", "on the cone"):
        for m in re.finditer(r"  .*" + kind + r".*= ([-+0-9.]+)([-+][0-9.]+)j", t):
            if "ω" in m.group(0)[:6] or kind == "on the cone" and "⟨u" in m.group(0):
                ctl.append(abs(complex(float(m.group(1)), float(m.group(2))) - 1))
    rows.append(f"| {d} | {q} | {nf.group(1)} | {cls:,} | $`{nf.group(3)} \\cdot {nf.group(4)}`$ | ${{`{sci(dev)}`}}$ | {len(vals)} forms, least control distance {min(ctl):.2f} |".replace("${`", "$`").replace("`}$", "`$"))
tab = "| $`d`$ | $`q`$ | forms of the proof | classes of the genus | level of $`K_0`$ | $`\\lvert \\text{ratio} - 1 \\rvert`$ at $`\\gamma z`$ | tested |\n|---|---|---|---|---|---|---|\n" + "\n".join(rows) + "\n"
open("work/level_table.md", "w").write(tab)
print(tab)
