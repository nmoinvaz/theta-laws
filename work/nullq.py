import sys, random
sys.path.insert(0, "/home/sprite/w20/work")
from kload import loadk
from collections import defaultdict
d, qmax = int(sys.argv[1]), int(sys.argv[2])
ks = loadk(d, qmax); qs = sorted(ks); y = [ks[q] for q in qs]
def conf(keys, y):
    cl = defaultdict(set)
    for k, v in zip(keys, y): cl[k].add(v)
    return len(cl), sum(len(s) > 1 for s in cl.values())
rng = random.Random(1)
print(d, len(qs))
for tag, mods in (("2^k", [2**k for k in range(3, 10)]), ("2^k d", [2**k * d for k in range(3, 9)]), ("2^k d^2", [2**k * d * d for k in range(3, 8)])):
    for N in mods:
        keys = [q % N for q in qs]
        c, b = conf(keys, y)
        nb = []
        for _ in range(200):
            yy = y[:]; rng.shuffle(yy); nb.append(conf(keys, yy)[1])
        print(tag, N, "classes", c, "conflicts", b, "null mean %.1f sd %.1f" % (sum(nb) / len(nb), (sum((x - sum(nb) / len(nb)) ** 2 for x in nb) / len(nb)) ** .5))
