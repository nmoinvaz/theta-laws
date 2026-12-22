import sys, time, pickle, resource
sys.path.insert(0, '/home/sprite/w6/laws')
import numpy as np, cypari2
from inert_weighted import genus_forms, counts, points
d = 43; q = 7; top = 1000
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
t = time.time()
cl, vecs, g, dims = genus_forms(pari, d, q, top)
print('genus_forms', time.time()-t, dims, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024, 'MB', flush=True)
pickle.dump({c: [int(x) for x in g[c][:top+1]] for c in (1,-1)}, open('/home/sprite/w6/work/gref_43.pkl','wb'))
rows = pickle.load(open('/home/sprite/w6/work/counts_43.pkl','rb'))
out = pickle.load(open('/home/sprite/w6/work/gcomb_43.pkl','rb'))
for c in (1,-1):
    coef, gg = out[c]
    ok = all(int(gg[m]) == int(g[c][m]) for m in range(top+1))
    print(c, 'combination (from counts_43) == inert_weighted g to', top, ok)
