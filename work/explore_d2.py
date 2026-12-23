import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import inert_base as B
import inert_262 as Q
import inert_259_kappa as K
import inert_local2 as LL
from inert_257 import kummer_class

d = int(sys.argv[1])
en = Q.engine(d, 400)
pari = en.pari
pari.setrand(1)
xiE, PE = kummer_class(pari, d, en.Lpol)
rows = []
for T in LL.pick_pairs259(en):
    g = LL.group_info(en, T)
    r = g["r"]
    G = B.xi_first(en, T, g, xiE) if r >= 2 else None
    if G is None:
        continue
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
    fld = LL.det_field(en, T, tab, 1, {})
    F = fld["F"]
    for j in range(1, r):
        for x in (1 << j, (1 << j) ^ 1):
            sol = Q.norm_solutions(en, T, fld, engm[x])
            if sol is not None:
                break
        else:
            continue
        ctx = B.entry_context(en, T, tab, engm, 1, x, fld, xiE, PE)
        dd = ctx["dd"]
        prs = dd["e1"] + dd["e2"]
        al0 = Q.alpha_of(pari, fld, sol[0])
        pv = [int(pari.nfeltval(F, al0, p)) % 2 for p in prs]
        hs = [(h["i1"], h["i2"], h["in2E"]) for h in dd["halves"]]
        print(d, T, "r", r, "x", x, "lam", ctx["lam_d"], "odd", pv, "halves(i1,i2,in2E)", hs, flush=True)
