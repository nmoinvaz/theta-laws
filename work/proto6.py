import sys, collections
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa as KK
import inert_kappa_field as KF
d = int(sys.argv[1]); qhi = int(sys.argv[2])
c = KF.winit(d)
pari, F = c["pari"], c["F"]
bnr = pari.bnrinit(F, pari("[1,[1,1]]"))
print("d", d, "narrow class number of F:", int(bnr.bnr_get_no()) if hasattr(bnr, "bnr_get_no") else bnr[4], " class number", int(F.bnf_get_no()))
print("signature rank of units:", len({tuple(int(s) < 0 for s in pari.nfeltsign(F, u)) for u in c["units"]}))
cnt = collections.Counter()
for q in KK.qlist(d, 1, qhi):
    if not KK.eligible(c, q): continue
    r = KK.kappa_q(c, q, 1, keep=True)
    order = KF.prime_order(r)
    for i in range(4):
        g = KF.generator(c, order[i])
        s = tuple(int(x) < 0 for x in pari.nfeltsign(F, g))
        cnt[(i, q % 4, s[0] == s[1])] += 1
for k, v in sorted(cnt.items()): print(k, v)
