import sys, os, json, itertools
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import numpy as np
import feat
from collections import defaultdict
from comp_an_lib import *
data = []
for f in sys.argv[1:]: data += json.load(open(f))
data = [d for d in data if all(p % 12 == 1 for p in d["ps"])]
print(len(data))
groups = defaultdict(list)
for d in data:
    groups[tuple(d["ex"])].append(d)
res = []
for ex, ds in sorted(groups.items()):
    if len(ds) < 25 or not any(e in (2, 6, 10) for e in ex): continue
    Fs = [feats(d) for d in ds]
    names = sorted(set().union(*[f.keys() for f in Fs]))
    X = np.array([[f.get(n, 0) for n in names] for f in Fs], np.uint8)
    y = np.array([int(eta(d["B"]) == 1) for d in ds], np.uint8)
    best = (0, None)
    for k in (1, 2, 3):
        for comb in itertools.combinations(range(len(names)), k):
            v = X[:, comb].sum(1) % 2
            ag = np.mean(v == y); ag2 = max(ag, 1 - ag)
            if ag2 > best[0]: best = (ag2, [names[c] for c in comb], ag > 0.5)
    print(ex, len(ds), round(best[0], 3), best[1:], flush=True)
