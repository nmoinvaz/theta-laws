import sys, time, json, resource
sys.path.insert(0, '/home/sprite/w6/laws')
import cypari2
from inert_weighted import genus
d = int(sys.argv[1])
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
t = time.time()
cl = genus(pari, d)
print(d, len(cl), time.time()-t, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
json.dump(cl, open(f'/home/sprite/w6/work/genus_{d}.json', 'w'))
