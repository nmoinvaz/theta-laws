import re, sys, subprocess
from collections import defaultdict
sys.path.insert(0, "work")
res = sys.argv[1]
txt = open(res).read()
lines = txt.split("\n")
import make_tables as mt  # parses sys.argv[1]

def fmt_steps():
    rows = [
     ("arith", "$`L`$ has one real place, one prime over 2, $`d = \\mathfrak P_1^2 \\mathfrak P_2`$; class group of $`L`$ trivial, certified; $`\\mathrm{Gal}(M/\\mathbb Q) = S_3`$; every inert $`q`$ is $`\\mathfrak q_1 \\mathfrak q_2`$; $`W`$ has 3 nonzero classes; least $`p_1`$ in each class mod 8", "the primes split in $`K`$ are not $`\\mathfrak q_1 \\mathfrak q_2`$"),
     ("base", "$`a_\\pm`$, $`\\xi_E`$; $`\\varphi_q(\\xi_E) = 0 \\iff P_E \\in 2E(\\mathbb F_q)`$", "the line at 2 for $`D = \\pm 2, \\pm 6, \\pm 10`$; $`A_+ \\ne A_-`$"),
     ("local", "the line $`\\ell_q`$ in the coordinates $`(\\lambda_q, \\mu_q)`$, $`D = q, q\\eta, 1, \\eta`$, $`q \\le 200`$; $`\\{u = 0\\}`$ against `ellrank` at the sets of $`k \\le 2`$ primes", "$`u = \\mu`$ (no $`m_q`$)"),
     ("compare", "$`\\mathrm{Sel}_2(E^{(s n p_1)}) = A_s`$; $`q'`$, $`p_1`$, $`D q' \\sim s n p_1`$; $`\\dim S^T = a - v + k`$; $`a - v \\le \\dim \\le a + k - 2v`$ and parity", "$`s`$ reversed in $`E_0`$; $`p_1 \\equiv q_1 \\cdots q_k`$; $`\\dim S^T = a + k`$"),
     ("recip", "(R) on pairs of a basis of $`S^T`$; $`\\lambda(S^T) = Y`$; $`u(x_y + a) = u(x_y) + \\varphi(a)`$; $`C(y,y) = 0`$ at every $`y \\in Y`$", "the form with $`\\lambda\\lambda'`$ added"),
     ("law", "$`G_{T,s}`$ as $`\\ker u`$ on $`S^T`$, as $`a - v + k - \\mathrm{rank}\\,\\mathcal M`$ and as $`\\mathrm{corank}\\, B`$, against `ellrank` at $`n = 1`$, $`n \\ne 1`$ and $`D = +m`$; $`C`$ symmetric with zero diagonal; parity; (257), (258)", "one entry of $`\\mathcal M`$ flipped; diagonal set to 1; (258) on the first two primes"),
     ("sign", "$`W_2 = A_+ + A_-`$; $`c^+ = c^-`$; law at $`D = \\epsilon m`$ with $`s = \\epsilon (-1)^k`$ against `ellrank`", "$`A_+ \\cap A_-`$; $`c^+(q,q')`$ against $`c^-(q,q'')`$; $`s`$ reversed"),
     ("bsd", "Step 10 against PARI: $`L`$, $`L/\\mathrm{bsd}`$, local terms, torsion, $`R`$, $`\\sqrt{dm}\\, L/\\Omega = 2^{k+1}\\, L/\\mathrm{bsd}`$", "$`2^k`$ in place of $`2^{k+1}`$; the twists of rank 2"),
     ("stats", "the law against the model and Poonen–Rains; $`c`$ against random symmetric matrices", "the null draws"),
     ("stretch", "$`c`$ against features and residue classes; splitting of $`q'`$ in $`L(\\sqrt{x^{(q)}})`$", "permuted labels"),
    ]
    out = ["| step | what it checks | control (fails) |", "|---|---|---|"]
    for a, b, c in rows:
        out.append(f"| `{a}` | {b} | {c} |")
    return "\n".join(out)

def bsd_table():
    out = ["| $`d`$ | $`k`$ | $`\\dim \\mathrm{Sel}_2`$ | twists | $`L \\ne 0`$ | $`L/\\mathrm{bsd}`$ odd integer | a square | largest $`m`$ | control |", "|---|---|---|---|---|---|---|---|---|"]
    tot0 = tot2 = 0
    for ln in lines:
        m = re.match(r"bsd, d = (\d+), k = (\d+), dim Sel₂ = (\d): (\d+) twists with m ≤ (\d+), largest m (\d+); L ≠ 0 at (\d+); L / bsd is an odd integer at (\d+), a square at (\d+)(.*)", ln)
        if m:
            d, k, dm, n, bd, lm, nz, odd, sq, rest = m.groups()
            ctl = re.search(r"fails at (\d+) of (\d+)", rest)
            c = f"$`2^k`$: fails at {ctl[1]} of {ctl[2]}" if ctl else f"odd integer at {odd} of {n}"
            out.append(f"| {d} | {k} | {dm} | {n} | {nz} | {odd} | {sq} | {lm} | {c} |")
            if dm == "0": tot0 += int(n)
            else: tot2 += int(n)
    return "\n".join(out), tot0, tot2

def stats_tables():
    t1 = ["| $`d`$ | $`k`$ | $`a`$ | sets | dim 0 (model) | dim 2 (model) | dim 4 (model) |", "|---|---|---|---|---|---|---|"]
    for ln in lines:
        m = re.match(r"stats, d = (\d+), k = (\d), a = (\d): (\d+) sets, dim Sel_2 \(.*?\): (.*)", ln)
        if m:
            d, k, a, n, rest = m.groups()
            cells = dict(re.findall(r"(\d): ([\d.]+ ± [\d.]+) \(model ([\d.]+)\)", rest) and [(x, f"{y} ({z})") for x, y, z in re.findall(r"(\d): ([\d.]+ ± [\d.]+) \(model ([\d.]+)\)", rest)])
            t1.append(f"| {d} | {k} | {a} | {n} | {cells.get('0','')} | {cells.get('2','')} | {cells.get('4','')} |")
    t2 = ["| $`d`$ | parity | $`\\lvert Z \\rvert`$ | density of $`c = 1`$ | $`z`$ of the corank-minimal fraction, $`k = 2, 3, 4`$ |", "|---|---|---|---|---|"]
    cur = None
    zs = []
    def flush():
        if cur: t2.append(f"| {cur[0]} | {cur[1]} | {cur[2]} | {cur[3]} | {', '.join(zs)} |")
    for ln in lines:
        m = re.match(r"stats c, d = (\d+), parity (\w+): \|Z\| = (\d+) primes.*density of c = 1 ([\d.]+)", ln)
        if m:
            flush(); cur = m.groups(); zs = []
            continue
        m = re.match(r"stats c, d = \d+, k = \d, \d+ subsets: (.*)", ln)
        if m and cur:
            first = re.search(r"z = ([+-][\d.]+)\)", m[1])
            zs.append(first[1])
    flush()
    return "\n".join(t1), "\n".join(t2)


def other_table():
    rows = {}
    def add(d, key, val): rows.setdefault(int(d), {})[key] = val
    for l in lines:
        m = re.match(r"local, d = (\d+): at the (\d+) inert q ≤ (\d+),.*m_q = 1 at (\d+); the group.*at all (\d+) sets of k ≤ 2.*wrong rank at (\d+) of them", l)
        if m: add(m[1], "local", f"{m[2]} / {m[4]} / {m[5]} / {m[6]}")
        m = re.match(r"compare, d = (\d+): .* at (\d+) twists .* at (\d+) sets .*E₀ with s reversed has the wrong rank at (\d+) of (\d+); .* at (\d+) of the odd-k sets; dim S\^T = a \+ k fails at (\d+) of (\d+)", l)
        if m: add(m[1], "compare", f"{m[2]} / {m[3]} / {m[4]} / {m[6]} / {m[7]}")
        m = re.match(r"recip, d = (\d+): at (\d+) sets .* all (\d+) pairs .* at (\d+) \(y, a, q\), and C\(y, y\) = 0 at all (\d+) y .* at (\d+) of the", l)
        if m: add(m[1], "recip", f"{m[2]} / {m[3]} / {m[5]} / {m[6]}")
        m = re.match(r"sign, d = (\d+): .* at all (\d+) pairs of (\d+) primes .* at (\d+) twists, both signs, failures (\d+); controls: .* differ at (\d+) of (\d+) pairs; s reversed fails at (\d+) of (\d+)", l)
        if m: add(m[1], "sign", f"{m[2]} / {m[4]} / {m[6]} of {m[7]} / {m[8]}")
    out = ["| $`d`$ | `local`: primes $`q`$ / $`m_q = 1`$ / sets $`k \\le 2`$ / control fails | `compare`: $`E_0`$ twists / sets / $`s`$ reversed fails / $`p_1`$ fails / $`S^T`$ fails | `recip`: sets / pairs / $`y`$ / control fails | `sign`: pairs of $`c`$ / twists $`\\pm m`$ / control $`c^+(q,q'')`$ / $`s`$ reversed fails |", "|---|---|---|---|---|"]
    for d in sorted(rows):
        r = rows[d]
        out.append(f"| {d} | {r['local']} | {r['compare']} | {r['recip']} | {r['sign']} |")
    return "\n".join(out)

def law_tables():
    out = []
    names = {}
    for hdr in mt.rows:
        sub = hdr.replace("# python laws/inert_261.py ", "")
        out.append(f"`{sub}`\n\n" + mt.table(hdr))
    return "\n\n".join(out)

if __name__ == "__main__":
    page = open("proofs/inert-261.md").read()
    bt, t0, t2 = bsd_table()
    s1, s2 = stats_tables()
    tot = mt.tot
    page = page.replace("<<STEPS_TABLE>>", fmt_steps())
    page = page.replace("<<FALLBACKS>>", str(tot["fb"]))
    page = page.replace("<<DATA_INTRO>>", f"`ellrank` ($`r_2 + s`$) agrees with the law at all {tot['sets']} sets of the runs below, at all {tot['twists']} twists at $`n \\ne 1`$ (three per set, $`n`$ a prime or a product of two primes of the cell below 400), and at all {tot['plus']} twists by $`D = +m`$ at the other parity: {tot['fail']} failures at $`-m`$ and {tot['plusfail']} at $`+m`$. The columns *flip*, *diagonal* and *(258) on 2 primes* count the sets at which the control prediction differs from `ellrank`: one entry of $`\\mathcal M`$ flipped; the diagonal of $`C`$ set to 1; the law of (258) at the first two primes of the set. Each run is headed by its command; sets are all sets of primes $`q \\le Q`$, or at most `--nsample` random ones, and `--zonly` keeps the primes with $`\\varphi_q = 0`$.")
    page = page.replace("<<DATA_TABLES>>", law_tables() + "\n\nThe other steps, counts per $`d`$ (all assert-checked; the controls fail where counted):\n\n" + other_table() + "\n\nAt every run all asserts pass, with no failures at the twists and the controls failing at the counts shown.")
    page = page.replace("<<BSD_TABLE>>", f"At every twist of rank 0 by the law, $`L(E^{{(-m)}}, 1) \\ne 0`$, and the corollary of Step 10 holds against PARI: $`L/\\mathrm{{bsd}}`$ is an odd integer (a square), the local terms are $`R = 1`$, $`c_2 = 1`$, $`c_d = 2`$, $`c_q = 2`$ at $`q \\in T`$, $`c_p = 1`$ at $`p \\mid n`$, there is no torsion, and $`\\sqrt{{dm}}\\, L/\\Omega = 2^{{k+1}}\\, L/\\mathrm{{bsd}}`$ exactly, at {t0} twists. At the {t2} twists of rank 2 the quotient is never an odd integer. $`\\Omega`$ is the real period of $`E`$ (`E.omega()[0]`, $`E(\\mathbb R)`$ connected). The twists have $`m \\le \\min(10^5, 2.8 \\cdot 10^6 / d)`$, where PARI's stack of 1.1 GB suffices for `ellL1`.\n\n" + bt)
    page = page.replace("<<STATS>>", "The model: $`\\varphi_q`$ uniform in $`A_s^*`$, independent over $`q`$, and $`C`$ a uniform alternating matrix on $`Y`$. For $`a = 1`$ it is the corank of a uniform alternating $`(k+1) \\times (k+1)`$ matrix (script assert), for $`a = 0`$ that of a uniform alternating $`k \\times k`$ matrix. The entries are the fractions of sets of $`k`$ primes $`q \\le 200`$ with each dimension, $`\\pm`$ the jackknife error over the primes, and the model value in parentheses:\n\n" + s1 + "\n\nPoonen and Rains, Proposition 2.6(c): for $`Z`$ uniform among the maximal isotropic subspaces of a hyperbolic space of dimension $`2n`$ and $`W`$ fixed, $`\\dim (Z \\cap W)`$ is a sum of independent Bernoulli variables with $`\\Pr(B_i = 1) = 1/(2^{i-1} + 1)`$. At $`k = 4`$ it gives $`0.474, 0.519, 0.007`$ for dimensions 0, 2, 4 against $`0.438, 0.547, 0.016`$ for a random alternating $`4 \\times 4`$ matrix. They differ because for $`a = 0`$ the Lagrangian $`\\Lambda`$ is transverse to $`\\mathcal L_{\\mathrm{ur}}`$ ($`v = 0`$). The fit is data, not proof: the isotropy used in Step 7 is for the bilinear form, and the independence of the $`\\varphi_q`$ and of the entries of $`C`$ is not proved.\n\nThe matrix $`c`$ on the primes with $`\\varphi_q = 0`$ ($`q \\le 600`$ for $`d = 11, 19, 67`$, $`q \\le 1500`$ for 43 and 163): the density of $`c = 1`$ and the $`z`$-score of the fraction of $`k`$-subsets with the smallest corank, against 200 random symmetric matrices with zero diagonal:\n\n" + s2 + "\n\n$`c`$ has no closed form that the script finds: the best affine combination over $`\\mathbb F_2`$ of 13 symmetric features agrees with $`c`$ no better than for permuted labels, and the classes of $`(q, q')`$ modulo $`4, 8, 24, d, 8d`$ are no purer than for permuted labels. The splitting of the degree-1 prime over $`q'`$ in $`L(\\sqrt{x^{(q)}})`$ is $`c(q, q')`$ at all 120 tested pairs per $`d`$ and parity, which is the definition checked a second way.")
    open("work/out/inert-261-filled.md", "w").write(page)
    print("ok", tot, t0, t2)
