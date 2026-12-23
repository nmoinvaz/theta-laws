import argparse
import json
import sys
import time
from multiprocessing import get_context

sys.path.insert(0, "/home/sprite/w25/laws")
sys.path.insert(0, "/home/sprite/w25/work")
import exp_b1 as X  # noqa: E402
import inert_259_kappa as K  # noqa: E402
import inert_262 as Q  # noqa: E402
import inert_local2 as LL  # noqa: E402
from inert_256_fit import same_class  # noqa: E402
from inert_257 import kummer_class  # noqa: E402
from inert_weighted import CURVES  # noqa: E402


def e_info(pari, d, PE, q):
    """E(F_q): order, 2-adic valuation, and the divisibility of P_E by 2^k"""
    Eq = pari.ellinit(CURVES[d], q)
    P = pari([pari.Mod(PE[0], q), pari.Mod(PE[1], q)])
    n = int(pari.ellcard(Eq))
    a = 0
    while n % 2 ** (a + 1) == 0:
        a += 1
    m = n // 2 ** a
    P2 = pari.ellmul(Eq, P, m)
    # 2-part order
    o = 1
    Q2 = P2
    while len(Q2) != 1:
        Q2 = pari.ellmul(Eq, Q2, 2)
        o += 1
    ordexp = o - 1
    return dict(n=n, a=a, ordexp=ordexp, cyclic=int(len(pari.ellgroup(Eq))) == 1 or (a < 2))


def halves(pari, d, PE, q, E, kmul=1):
    """short model over F_q, the points R in E(F_q) with 2R = P_E, and the data to read their square roots"""
    c4, c6 = int(E[9]), int(E[10])
    A4, A6 = -27 * c4, -54 * c6
    b2 = E[5]
    Eq = pari.ellinit([A4 % q, A6 % q], q)
    if kmul != 1:
        PE = pari.ellmul(E, PE, kmul)
    x, y = PE[0], PE[1]
    a1, a3 = int(E[0]), int(E[2])
    X = 36 * x + 3 * b2
    Y = 108 * (2 * y + a1 * x + a3)
    P = pari([pari.Mod(X, q), pari.Mod(Y, q)])
    assert int(pari.ellisoncurve(Eq, P)) == 1
    den = int(pari.denominator(X))
    rX = int(pari.sqrtint(den))
    assert rX * rX == den
    pts = []
    for xx in range(q):
        for R in pari.ellordinate(Eq, xx):
            Rp = pari([pari.Mod(xx, q), R])
            if pari.ellmul(Eq, Rp, 2) == P:
                pts.append((xx, int(pari.lift(R))))
    n = int(pari.ellcard(Eq))
    a = 0
    while n % 2 ** (a + 1) == 0:
        a += 1
    out = []
    for xx, yy in pts:
        Rp = pari([pari.Mod(xx, q), pari.Mod(yy, q)])
        R2 = pari.ellmul(Eq, Rp, n // 2 ** a)
        in2 = len(pari.ellmul(Eq, R2, 2 ** (a - 1))) == 1
        out.append(dict(X=xx, Y=yy, in2E=int(in2)))
    return dict(A4=A4, rX=rX, halves=out, a=a, X=X, den=den)


def eps_of(pari, F, R, xi, prime, h, A4, rX, wl):
    """eps = +1 or -1 with rho-bar = eps * rX * s-bar at the prime of F, s-bar = ((X_R - t)^2 - f'(t)) / (2 Y_R)"""
    mp = pari.nfmodprinit(F, prime)
    t_abs = pari.lift(pari.rnfeltreltoabs(R, pari(f"Mod(t, x^2 - ({xi}))")))
    r_abs = pari.lift(pari.rnfeltreltoabs(R, pari(f"Mod(x, x^2 - ({xi}))")))
    Fpol = F.nf_get_pol()
    w_abs = pari.lift(pari.rnfeltreltoabs(R, pari.Mod(wl, pari(f"x^2 - ({xi})"))))
    r_abs = pari.lift(pari.Mod(r_abs, Fpol) / pari.Mod(w_abs, Fpol))
    tb = pari.nfmodpr(F, t_abs, mp)
    rb = pari.nfmodpr(F, r_abs, mp)
    sb = ((h["X"] - tb) ** 2 - (3 * tb ** 2 + A4)) / (2 * h["Y"])
    ratio = rb / (rX * sb)
    if ratio == 1:
        return 1
    assert ratio == -1, ratio
    return -1


def run(a):
    t0 = time.time()
    outf = open(a.out, "a")
    for d in a.d:
        en = Q.engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        xiE, PE = kummer_class(pari, d, en.Lpol)
        qs = [q for q in en.pool if a.qmin <= q <= a.Q]
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            for q in qs:
                T = (q,)
                if len(en.sel(T, 1)) < 2:
                    continue
                g = LL.group_info(en, T)
                if g["r"] != 2:
                    continue
                G = g["G"]
                xs = [en.element(m, T) for m in G]
                tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
                engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(2)}
                e = [cm for cm in tab if same_class(pari, en.Lnf, tab[cm][0], xiE)]
                assert len(e) == 1
                e = e[0]
                m_ = Q.fund(q)
                got, fb = Q.ranks(pool, {m_})
                kappa = int(got[m_][2] == 2)
                fcache = {}
                fld = LL.det_field(en, T, tab, e, fcache)
                F = fld["F"]
                rec = dict(d=d, q=q, kappa=kappa, triv=[int(v) for v in tab[e][1]], ei=e_info(pari, d, PE, q), alphas=[])
                for x in [cm for cm in tab if cm != e]:
                    sol = Q.norm_solutions(en, T, fld, engm[x])
                    if sol is None:
                        continue
                    part, kern = sol
                    rec["x_triv"] = [int(v) for v in tab[x][1]]
                    prs = pari.idealprimedec(F, q)
                    d1 = [p for p in prs if int(p[3]) == 1]
                    d2 = [p for p in prs if int(p[3]) == 2]
                    p2 = pari.idealprimedec(F, 2)
                    al_info = []
                    for kmul in (1, 3, 5, 7, 9):
                        hv = halves(pari, d, PE, q, en.E, kmul) if q > 3 else None
                        if hv is None:
                            break
                        xiP = pari.lift(pari.Mod(hv["den"] * (hv["X"] - pari("t")), en.Lpol))
                        wsq = pari.lift(pari.Mod(tab[e][0], en.Lpol) / pari.Mod(xiP, en.Lpol))
                        wl = pari.lift(pari.nfroots(en.Lnf, pari("x") ** 2 - wsq)[0])
                        try:
                            al_info = []
                            for h in hv["halves"]:
                                e1 = [eps_of(pari, F, fld["R"], tab[e][0], p, h, hv["A4"], hv["rX"], wl) for p in d1]
                                e2 = [eps_of(pari, F, fld["R"], tab[e][0], p, h, hv["A4"], hv["rX"], wl) for p in d2]
                                al_info.append(dict(in2E=h["in2E"], e1=e1, e2=e2, kmul=kmul))
                            break
                        except Exception as ex:  # noqa: BLE001
                            al_info = [dict(error=str(ex)[:60], kmul=kmul, in2E=h["in2E"]) for h in hv["halves"]]
                    rec["halves"] = al_info
                    zq = None
                    if not tab[e][1][0]:
                        zq = X.find_zD(en, fld, tab[e][0], -q, seed=e, prec=11)
                    for c in range(1 << len(kern)):
                        bits = part
                        for i, kv in enumerate(kern):
                            if c >> i & 1:
                                bits ^= kv
                        al = Q.alpha_of(pari, fld, bits)
                        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
                        assert ok
                        if tab[e][1][0]:
                            l2 = [int(pari.nfhilbert(F, -q, al, p) == -1) for p in p2]
                        else:
                            l2 = [LL.sym_P(pari, F, al, zq)]
                        sg = pari.nfeltsign(F, al)
                        rec["alphas"].append(dict(
                            l2=l2, linf=[int(int(s) < 0) for s in sg],
                            l1=[int(pari.nfhilbert(F, -q, al, p) == -1) for p in d1],
                            l2q=[int(pari.nfhilbert(F, -q, al, p) == -1) for p in d2],
                            v1=[int(pari.nfeltval(F, al, p)) % 2 for p in d1],
                            v2=[int(pari.nfeltval(F, al, p)) % 2 for p in d2]))
                    break
                outf.write(json.dumps(rec) + "\n")
                outf.flush()
                print(d, q, kappa, rec["triv"], rec["ei"], len(rec["alphas"]), f"{time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=[19])
    ap.add_argument("--Q", type=int, default=200)
    ap.add_argument("--qmin", type=int, default=0)
    ap.add_argument("--Qpool", type=int, default=400)
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--out", default="exp3.jsonl")
    run(ap.parse_args())
