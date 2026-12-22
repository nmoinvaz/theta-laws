import pickle, random
exec(open('an2.py').read().split("for fn in")[0])
rows = pickle.load(open("fam_11_13_60000.pkl", "rb"))
random.seed(5)
for trial in range(3):
    primes = sorted({p for m, fa, *_ in rows for p in fa}); pidx = {p: i for i, p in enumerate(primes)}
    N = len(primes) + 1; A = []; b = []
    for m, fa, r1, r2, s in rows:
        v = 1 << len(primes)
        for p in fa: v ^= 1 << pidx[p]
        A.append(v); b.append(random.randint(0, 1))
    print("random y control:", solve_rank(A, b, N))
