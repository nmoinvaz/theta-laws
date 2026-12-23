import itertools
import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import inert_base as B
import inert_262 as Q
import inert_259_kappa as K
import inert_local2 as LL
from inert_256_fit import same_class
from inert_257 import kummer_class

d = int(sys.argv[1])
en = Q.engine(d, 400)
pari = en.pari
pari.setrand(1)
xiE, PE = kummer_class(pari, d, en.Lpol)
for T in LL.pick_pairs259(en):
    g = LL.group_info(en, T)
    if g["r"] != 2 or B.xi_first(en, T, g, xiE) is None:
        continue
    G = B.xi_first(en, T, g, xiE)
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(2)}
    fld = LL.det_field(en, T, tab, 1, {})
    F = fld["F"]
    for x in (2, 3):
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is not None:
            break
    part, kern = sol
    ctx = B.entry_context(en, T, tab, engm, 1, x, fld, xiE, PE)
    dd = ctx["dd"]
    nb = len(fld["basis"])
    prs = dd["e1"] + dd["e2"]
    def par(el):
        return [int(pari.nfeltval(F, el, p)) % 2 for p in prs]
    print(f"d={d} T={T} nbasis={nb} kern={len(kern)} lam_d={ctx['lam_d']} part={part:0{nb}b}")
    al0 = Q.alpha_of(pari, fld, part)
    # aligned bits per half
    for hd, h in enumerate(dd["halves"]):
        idx = [h["i1"], 2 + h["i2"]]
        def phi(el):
            v = par(el)
            return (v[idx[0]] + v[idx[1]]) % 2
        flag = ctx["lam_d"] * (1 - h["in2E"])
        vals = []
        for c in range(1 << len(kern)):
            bits = part
            for i, kv in enumerate(kern):
                if c >> i & 1:
                    bits ^= kv
            vals.append((phi(Q.alpha_of(pari, fld, bits)) + flag) % 2)
        print("   aligned idx", h["i1"], h["i2"], "stored alpha parities", par(al0))
        print(f"   half {hd} in2E={h['in2E']}: Phi_d at stored alpha = {vals[0]}; over the coset: {sum(vals)} of {len(vals)} are 1")
        lin = [(phi(Q.alpha_of(pari, fld, kv))) for kv in kern]
        print("   kernel vectors nu:", lin)
