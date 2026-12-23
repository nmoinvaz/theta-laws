import re, sys
txt = open(sys.argv[1]).read()
blocks = re.split(r"^## ", txt, flags=re.M)[1:]
for b in blocks:
    head = b.splitlines()[0]
    m = re.search(r"--d (\d+).*?--first (\d+) --lo (\d+)(?: --qmax (\d+))?.*?--near (\d+) --nnear (\d+)", head)
    d = re.search(r"--d (\d+)", head).group(1)
    near = re.search(r"--near (\d+)", head)
    first = re.search(r"--first (\d+)", head).group(1)
    qmax = re.search(r"--qmax (\d+)", head)
    kind = "q<=200" if qmax else (f"near {near.group(1)}" if first == "0" else "first30+near1e4")
    eq = re.search(r"d = \d+: (\d+) eligible q", b)
    tw = re.search(r"twists (\d+); failures of the law (\d+); r2 \+ s = 2 at (\d+); s = 2 at (\d+); ellrank direct call \(PARI bug\) at (\d+)", b)
    pr = re.search(r"mean ([\d.]+) s, max ([\d.]+) s per q; ellrank: mean ([\d.]+) s", b)
    ct = re.search(r"alpha in place of alpha\* (\d+) \((\d+) q.*?1 - kappa (\d+); kappa and S of the next q (\d+)", b)
    un = re.search(r"(\d+) generators, (\d+) different from g, (\d+) with some.*?unchanged at (\d+) of (\d+)", b)
    wall = re.search(r"^wall (\d+) s total", b, flags=re.M)
    print(d, kind, "q:", eq and eq.group(1), "twists/fail/r2s/s2/fb:", tw and tw.groups(), "t_pred/max/ell:", pr and pr.groups(),
          "ctl(alpha,q_alpha,1-k,other):", ct and ct.groups(), "units:", un and un.groups(), "wall", wall and wall.group(1))
