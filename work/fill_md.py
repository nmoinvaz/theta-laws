import re

W = "/home/sprite/w34/work/"


def read(d):
    if d == 11:
        a = open(W + "test11a.txt").read().split("\n")
        b = open(W + "test11b.txt").read().split("\n")
        return a + b
    return open(W + f"test{d}.txt").read().split("\n")


def maxnull(l):
    return max(float(x) for x in re.search(r"shuffle\(s\) of κ: ([0-9., ]+)$", l).group(1).split(","))


rows = []
extra = {}
for d in (11, 19, 43, 67, 163):
    t = read(d)
    r = {"d": d}
    head = [l for l in t if l.startswith(f"d = {d}:")][0]
    m = re.match(r"d = \d+: (\d+) eligible q in \[(\d+), (\d+)\], (\d+) bits; share of κ = 1 ([0-9.]+)%", head)
    r["N"], r["hi"], r["share"] = m.group(1), m.group(3), m.group(5)
    i = t.index("  target κ")
    j = [k for k, l in enumerate(t) if l.startswith("  target ") and k > i][0]
    zc, zp, pure = [], [], 0
    for l in t[i + 1:j]:
        m = re.match(r"\s+(.+?)\s+(\d+) bits, m =\s+(\d+), mean\s+([0-9.]+), χ²/df\s+([0-9.]+) \(z\s*([+-][0-9.]+)\), "
                     r"purity ([0-9.]+) vs ([0-9.]+) \(z\s*([+-][0-9.]+)\), pure classes (\d+)/(\d+)", l)
        if m and "generators" not in m.group(1):
            zc.append(float(m.group(6)))
            zp.append(float(m.group(9)))
            pure += int(m.group(10))
    r["zc"] = f"{min(zc):+.1f} to {max(zc):+.1f}"
    r["zp"] = f"{min(zp):+.1f} to {max(zp):+.1f}"
    r["pure"] = pure
    for l in t:
        for key, tag in (("gov", "  governed bits (P_E"), ("nsp", "  governed bits + normalized")):
            if l.startswith(tag):
                kind = "par" if "correlation with a parity" in l else "chi"
                best = float(re.search(r"largest ([0-9.]+) at", l).group(1))
                r[f"{key}_{kind}"] = f"{best:.1f} ({maxnull(l):.1f})"
        if l.startswith("    κ, governed + all normalized"):
            r["aff"] = l.split(":", 1)[1].strip()
        if l.startswith("    κ, governed bits + normalized generator symbols:"):
            r["quad"] = l.split(":", 1)[1].strip()
        if l.startswith("    κ, governed bits: no solution") or l.startswith("    κ, governed bits: exact"):
            r.setdefault("quadgov", l.split(":", 1)[1].strip())
        if l.startswith("    generator symbols that are themselves"):
            r["nsq"] = l.split(":", 1)[1].strip()
        m = re.match(r"\s+spin0\s+bit = 1 at\s+([0-9.]+)%; κ = 1: ([0-9.]+)% / ([0-9.]+)%, z ([+-][0-9.]+)", l)
        if m:
            r["spin0"] = m.group(4)
        if "the normalized generator symbols as targets" in l:
            r["nt"] = l
        if l.startswith("  parity of v(α)"):
            r["odd"] = l.split("):", 1)[1].strip()
    rows.append(r)
for r in rows:
    print(r["d"], {k: v for k, v in r.items() if k not in ("nt",)})
    print()


def cell_quad(r):
    q = r.get("quad", "no solution")
    if q.startswith("exact"):
        m = re.search(r"needed: (\[.*\])", q)
        return "yes, with " + ", ".join(f"$`N_{{{x[5:]}}}`$" for x in eval(m.group(1)))
    return "none"


def cell_aff(r):
    a = r.get("aff", "no solution")
    return "none" if a.startswith("no") else a.split(": ", 1)[1].replace("Nspin", "N").replace(" + 1", " + 1")


lines = ["| $`d`$ | eligible $`q`$ | $`q \\le`$ | share of $`\\kappa = 1`$ | 13 governed groups: $`\\chi^2`$ z, purity z | best parity of $`\\le 3`$ governed bits (shuffle) | best $`\\chi^2`$ of $`\\le 3`$ governed bits (shuffle) | with normalized generator symbols: parity (shuffle) | $`\\chi^2`$ (shuffle) | exact affine fit | exact quadratic fit |",
         "|---|---|---|---|---|---|---|---|---|---|---|"]
for r in rows:
    lines.append(f"| {r['d']} | {r['N']} | {r['hi']} | {r['share']}% | {r['zc']}; {r['zp']} | {r['gov_par']} | {r['gov_chi']} | "
                 f"{r['nsp_par']} | {r['nsp_chi']} | {cell_aff(r)} | {cell_quad(r)} |")
print("\n".join(lines))
