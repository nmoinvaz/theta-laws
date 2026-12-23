"""Is κ(q) of the law (256) a function of the Frobenius of q in an explicit finite extension? Data at every eligible q.

Notation of inert_kappa.py and proofs/inert-kappa.md. For d in {11, 19, 43, 67, 163} and q inert in K = Q(√−d) with
P_E ∈ 2E(F_q), κ(q) is evaluated by the formula of inert_kappa.py. For each such q the script also records bits that
are computable at q:

  P_j      [P_E ∈ 2^j E(F_q)], j = 2..6 (E(F_q) is cyclic of order q + 1)
  q64      q mod 64
  L_i, L4_i  [β_i nonsquare], [β_i not a 4th power] at the primes 𝔮_1, 𝔮_2 of L over q (degrees 1, 2), for a basis β_i
           of L(S_0, 2), S_0 = {2, d}: Frobenius of q in the Kummer extension L̃(√L(S_0, 2)) and its quartic layer
  F_i, F4_i  the same at the four primes of F = L(√ξ_E) over q, in the order (aligned of degree 1, other of degree 1,
           aligned of degree 2, other of degree 2) as in inert_kappa.py, for a basis of F(S_0, 2)
  Rd_i@k, Rs_i@k, R2_i  for the normalized generator of the i-th prime: its Legendre symbol at the k-th prime of F
           over d, its sign at the k-th real place, and the 2-adic symbol ℓ_2(·) of the formula (it depends on q mod 8):
           the Frobenius of the prime in the ray class field of F of conductor 8d∞ as far as the formula uses it
  Fspin_i@j  the symbol of a generator of the i-th prime of F over q (order above) at the j-th prime; Nspin_i@j the
           same for the generator times the unit that makes four Hilbert symbols at primes over 2 and d vanish (fixed
           up to squares, so a function of the prime)
  spin     (π_q / 𝔮_2), π_q a generator of 𝔮_1 (L has class number 1), and the same with π_q replaced by π_q ε^{χ(π_q)}
           for the characters χ of L^× (Hilbert symbols at the primes over 2 and d) with χ(ε) = 1, χ(−1) = 0, which
           fix the generator up to squares: the shape of the spin of FIMR for the cyclic cubic L̃/K: 𝔮_1 L̃ is a prime
           and its conjugates under the 3-cycle lie over 𝔮_2

Parts:
  scan   κ and the bits at every eligible q in [QLO, QHI]; one line per q to --dump
  test   from dumps: the classes of q by the joint value of a group of bits, the count and share of κ = 1 per class,
         a χ² test that the share is the same in all classes (a governed bit has share 0 or 1 in every class), the same
         for the controls (a governed bit, the shuffled κ), and the maximum over all sets of at most 3 bits of the
         correlation with κ and of the χ² of κ against the set

  oor    the fit of proofs/inert-kappa.md, fixed and not refit, against the formula of (256) at every eligible q of
         [QLO, QHI]; failures and the controls (the fit with one term dropped, N_{3@0} in place of N_{3@1})
  defect for each q: the class ζ = N_{F/L}(ĝ) ξ'' of the normalized generator ĝ of each prime of degree 2 in L(S_0, 2),
         the element u of F(S_0, 2) with N(u) ≡ ζ, the exact formula of (256) at ĝ u (checked by nffactor and
         idealfactor), the fit of the page at ĝ, the correction Γ, the affine fit at ĝ u, and the exact finite facts of
         proofs/inert-kappa-2.md at d (h(F), h⁺(F), the discriminant of FK, norms of units, the classes allowed);
         controls: terms dropped, shuffled κ, the governed [H ∉ 2E]
  normal for each q: the generator g of proofs/inert-kappa-3.md (a totally positive generator of the other prime of
         degree 2, times a totally positive generator of a prime over each prime of L over d where ξ'' has odd
         valuation at d at d = 43, 163, times a unit at d = 19), its class ζ, admissibility by nffactor and
         idealfactor, the fit at g, the bit of g at d = 19, ν(ξ'') as a Frobenius bit at d = 43, 163, other totally
         positive generators, and the controls (terms dropped, no factor, a generator with unequal real signs)
  share  the symbols N_3@1(g), N_3@2(g) of the normalized generators against the governed bits, from the dumps of
         normal: χ² over the classes of a group, parities of at most 3 bits, any function of at most 3 bits, and the
         controls κ + N_3@1 + N_3@2 (governed) and a shuffled target

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 11
       --qlo 1 --qhi 3000000 --dump PREFIX_11.txt [--workers 3]
       uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 11
       --dump PREFIX            (reads PREFIX_11.txt, written by the scan)
       uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 11
       --qlo 10000000 --qhi 11500000 --workers 3
       uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 19
       --qlo 1 --qhi 1000000 --workers 3
       uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 43
       --qlo 1 --qhi 500000 --workers 3 --dump 'DUMP_{d}_a.json'
       uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 43
       --dumps 'DUMP_{d}_a.json' 'DUMP_{d}_b.json'
"""

import argparse
import json
import math
import random
import time
from multiprocessing import get_context

import numpy as np

import inert_kappa as KK
import inert_base as B
import inert_261 as J
import inert_262 as Q
from inert_256_fit import combine, f2_space, same_class
from inert_weighted import CURVES

_w = {}


def winit(d):
    c = KK.init(d)
    pari, en, d = c["pari"], c["en"], c["d"]
    Lb = pari.bnfinit(en.Lpol, 1)
    assert int(Lb.bnf_get_no()) == 1
    lb = f2_space(pari, Lb, [2, d])
    fb = f2_space(pari, c["F"], [2, d])
    eps = pari.lift(Lb.bnf_get_fu()[0])
    prs = [pr for p in (2, d) for pr in pari.idealprimedec(Lb, p)]
    chis, seen = [], set()
    for pr in prs:
        for a in list(lb) + [pari(f"t + {k}") for k in range(-6, 7)]:
            if not (int(pari.nfhilbert(Lb, eps, a, pr)) == -1 and int(pari.nfhilbert(Lb, -1, a, pr)) == 1):
                continue
            sig = (int(pr[0]),) + tuple(int(pari.nfhilbert(Lb, x, a, pr)) for x in lb)
            if sig not in seen:
                seen.add(sig)
                chis.append((pr, a))
    c.update(Lb=Lb, lb=lb, fb=fb, eps=eps, chis=chis[:4])
    norm_setup(c)
    c["prd"] = list(pari.idealprimedec(c["F"], d))
    c["r1"] = len(pari.nfeltsign(c["F"], pari(1)))
    _w.clear()
    _w.update(c)
    return c


def column(c, x, col):
    pari, F = c["pari"], c["F"]
    if col[0] == "leg":
        return 1 - int(pari.nfislocalpower(F, col[1], x, 2))
    return int(pari.nfhilbert(F, x, col[2], col[1]) == -1)


def norm_setup(c):
    """units of F and columns (Legendre symbols at the primes over d, Hilbert symbols with an element of B at the
    primes over 2 and d) on which the symbols of the units are independent: a generator times a unit is normalized by
    killing these symbols, which fixes it up to squares"""
    pari, F = c["pari"], c["F"]
    units = [pari(-1)] + [pari.lift(u) if pari.type(u) == "t_POLMOD" else u for u in F.bnf_get_fu()]
    prd = list(pari.idealprimedec(F, c["d"]))
    prs = [pr for p in (2, c["d"]) for pr in pari.idealprimedec(F, p)]
    bs = list(c["fb"]) + [pari("x"), pari("x + 1"), pari("x - 1"), pari("x + 2"), pari("2*x + 1")]
    cols = [("leg", pr) for pr in prd] + [("hil", pr, b) for pr in prs for b in bs]
    k = len(units)
    J, rows = [], [[] for _ in units]
    for col in cols:
        new = [r + [column(c, u, col)] for r, u in zip(rows, units)]
        if f2_rank(new) == len(J) + 1:
            rows, J = new, J + [col]
        if len(J) == k:
            break
    assert len(J) == k, "the units are not independent in the symbols"
    table = {}
    for e in range(1 << k):
        key = tuple(sum(rows[i][j] * (e >> i & 1) for i in range(k)) % 2 for j in range(k))
        table[key] = e
    assert len(table) == 1 << k
    c.update(units=units, ncols=J, ntable=table)


def f2_rank(rows):
    rows = [int("".join(str(b) for b in r), 2) for r in rows]
    rk = 0
    for _ in range(len(rows)):
        piv = max(rows, default=0)
        if piv == 0:
            break
        rk += 1
        top = piv.bit_length() - 1
        rows = [r ^ piv if r >> top & 1 else r for r in rows if r != piv]
    return rk


def normalized(c, gen):
    """gen times the unit that makes its symbols at the columns of norm_setup 0"""
    pari, F = c["pari"], c["F"]
    key = tuple(column(c, gen, col) for col in c["ncols"])
    e = c["ntable"][key]
    out = gen
    for i, u in enumerate(c["units"]):
        if e >> i & 1:
            out = pari.lift(pari.Mod(out * u, F.nf_get_pol()))
    return out


def nonsq(pari, nf, pr, x, n):
    return 1 - int(pari.nfislocalpower(nf, pr, x, n))


def p_bits(c, q):
    pari, d = c["pari"], c["d"]
    PE = c["PE"]
    if int(pari.denominator(PE[0])) % q == 0:
        return [1] * 5
    Eq = pari.ellinit(CURVES[d], q)
    P = pari([pari.Mod(PE[0], q), pari.Mod(PE[1], q)])
    n = q + 1
    out = []
    for j in range(2, 7):
        g = math.gcd(n, 2 ** j)
        out.append(int(len(pari.ellmul(Eq, P, n // g)) == 1))
    return out


def spin_bits(c, q):
    pari, Lb = c["pari"], c["Lb"]
    prs = sorted(pari.idealprimedec(Lb, q), key=lambda p: int(p[3]))
    q1, q2 = prs
    gen = pari.bnfisprincipal(Lb, q1, 1)[1]
    pi = pari.lift(pari.nfbasistoalg(Lb, gen))
    sp0 = nonsq(pari, Lb, q2, pi, 2)
    se = nonsq(pari, Lb, q2, c["eps"], 2)
    out = [sp0, se]
    for pr, a in c["chis"]:
        k = int(pari.nfhilbert(Lb, pi, a, pr) == -1)
        out.append(sp0 ^ (k & se))
    return out, prs


def bit_names(c):
    nl, nf, nc = len(c["lb"]), len(c["fb"]), len(c["chis"])
    names = [f"P{j}" for j in range(2, 7)] + ["q64"]
    names += [f"L{i}@{t}" for i in range(nl) for t in (1, 2)] + [f"L4_{i}@{t}" for i in range(nl) for t in (1, 2)]
    names += [f"F{i}@{t}" for i in range(nf) for t in ("a1", "b1", "a2", "b2")]
    names += [f"F4_{i}@{t}" for i in range(nf) for t in ("a1", "a2")]
    names += ["spin0", "eps@2"] + [f"spin_chi{j}" for j in range(nc)]
    names += [f"Fspin{i}@{j}" for i in range(4) for j in range(4) if i != j]
    names += [f"Nspin{i}@{j}" for i in range(4) for j in range(4) if i != j]
    for i in range(4):
        names += [f"Rd{i}@{k}" for k in range(len(c["prd"]))] + [f"Rs{i}@{k}" for k in range(c["r1"])] + [f"R2_{i}"]
    return names


def ell2_bit(c, r, g, q):
    """ℓ_2 of the formula at g; where ξ_E is trivial at 2 (type A) the two primes over 2 need not agree for g, and the
    first one is taken"""
    pari, F = c["pari"], c["F"]
    if bool(r["triv2"]):
        return int(pari.nfhilbert(F, KK.class_rep(q), g, pari.idealprimedec(F, 2)[0]) == -1)
    return B.ell2(r["en"], r["fld"], r["xi"], False, g, KK.class_rep(q), c["zc"])


def prime_order(r):
    """the four primes of F over q: aligned of degree 1, other of degree 1, aligned of degree 2, other of degree 2"""
    d1, d2, i1, i2 = r["d1"], r["d2"], r["i1"], r["i2"]
    return [d1[i1], d1[1 - i1], d2[i2], d2[1 - i2]]


def generator(c, pr):
    """the generator of PARI of the prime pr of F (F has class number 1)"""
    pari, F = c["pari"], c["F"]
    return pari.lift(pari.nfbasistoalg(F, pari.bnfisprincipal(F, pr, 1)[1]))


def features(c, q):
    pari = c["pari"]
    r = KK.kappa_q(c, q, 1, keep=True)
    fb, lb, Lb, F = c["fb"], c["lb"], c["Lb"], c["F"]
    pb = p_bits(c, q)
    sb, lprs = spin_bits(c, q)
    q1, q2 = lprs
    bits = list(pb) + [q % 64]
    bits += [nonsq(pari, Lb, pr, x, 2) for x in lb for pr in (q1, q2)]
    bits += [nonsq(pari, Lb, pr, x, 4) for x in lb for pr in (q1, q2)]
    order = prime_order(r)
    bits += [nonsq(pari, F, pr, x, 2) for x in fb for pr in order]
    bits += [nonsq(pari, F, pr, x, 4) for x in fb for pr in (order[0], order[2])]
    bits += sb
    gens = []
    for i in range(4):
        gen = generator(c, order[i])
        bits += [nonsq(pari, F, order[j], gen, 2) for j in range(4) if j != i]
        gens.append(normalized(c, gen))
    for i in range(4):
        bits += [nonsq(pari, F, order[j], gens[i], 2) for j in range(4) if j != i]
    for i in range(4):
        bits += [nonsq(pari, F, pr, gens[i], 2) for pr in c["prd"]]
        bits += [int(int(v) < 0) for v in pari.nfeltsign(F, gens[i])]
        bits.append(ell2_bit(c, r, gens[i], q))
    al = r["al"]
    odd = [int(pari.nfeltval(F, al, pr)) % 2 for pr in order]
    row = dict(q=q, kappa=r["kappa"], l2=r["l2"], li=r["li"], sp=r["sp"], tq=r["tq"], aligned=int(r["aligned"]),
               in2E=r["in2E"], odd=sum(b << i for i, b in enumerate(odd)))
    return row, bits


FIT = ("P2", "q3", "N3@1", "N3@2", "Rs3@1", "R2_3")


def fit_bits(c, r, q):
    """the bits of the fit of proofs/inert-kappa.md at q, for the normalized generator of the other prime of degree 2,
    and the symbol of that generator at the aligned prime of degree 1 (for a control)"""
    pari, F = c["pari"], c["F"]
    order = prime_order(r)
    g = normalized(c, generator(c, order[3]))
    return {"P2": p_bits(c, q)[0], "q3": int(q % 4 == 3), "N3@1": nonsq(pari, F, order[1], g, 2),
            "N3@2": nonsq(pari, F, order[2], g, 2), "Rs3@1": int(int(pari.nfeltsign(F, g)[1]) < 0),
            "R2_3": ell2_bit(c, r, g, q), "N3@0": nonsq(pari, F, order[0], g, 2)}


def oor_job(qs):
    c = _w
    out = []
    for q in qs:
        if not KK.eligible(c, q):
            continue
        r = KK.kappa_q(c, q, 1, keep=True)
        out.append((q, r["kappa"], fit_bits(c, r, q)))
    return out


def oor(a):
    """the fixed fit FIT against the formula of (256) at the q of [QLO, QHI]; no refit"""
    for d in a.d:
        t0 = time.time()
        qs = KK.qlist(d, a.qlo, a.qhi)
        with get_context("spawn").Pool(a.workers, initializer=winit, initargs=(d,)) as pool:
            rows = []
            for out in pool.imap_unordered(oor_job, KK.chunks(qs, a.chunk)):
                rows += out
        rows.sort(key=lambda t: t[0])
        n = len(rows)
        pred = [sum(b[t] for t in FIT) % 2 for _, _, b in rows]
        bad = [q for (q, k, _), p in zip(rows, pred) if k != p]
        ctl = {f"no {t}": sum(k != (p ^ b[t]) for (_, k, b), p in zip(rows, pred)) for t in FIT}
        ctl["N3@0 in place of N3@1"] = sum(k != (p ^ b["N3@1"] ^ b["N3@0"]) for (_, k, b), p in zip(rows, pred))
        k1 = sum(k for _, k, _ in rows)
        print(f"d = {d}, q in ({a.qlo}, {a.qhi}]: {len(qs)} inert q, {n} eligible q ({rows[0][0]} to {rows[-1][0]}), "
              f"κ = 1 at {k1} ({100 * k1 / n:.2f}%); fit {' + '.join(FIT)}: failures {len(bad)}"
              + (f" at q = {bad[:10]}" if bad else "") + "; controls, failures: "
              + ", ".join(f"{k_} {v} ({100 * v / n:.1f}%)" for k_, v in ctl.items())
              + f"; wall {time.time() - t0:.0f} s on {a.workers} workers", flush=True)
        assert all(v > 0.2 * n for v in ctl.values()), "a control does not fail"


def dwinit(d):
    """winit with the data of the correction: the classes of L(S_0, 2) by their Hilbert symbols and the norm map on the
    basis of F(S_0, 2)"""
    c = winit(d)
    pari, Lb, F = c["pari"], c["Lb"], c["F"]
    lb = list(c["lb"])
    c["lprs"] = [pr for p in (2, d) for pr in pari.idealprimedec(Lb, p)]
    c["aset"] = lb + [pari(f"t + {k}") for k in range(-4, 5)]
    c["lelts"] = {}
    for m in range(1 << len(lb)):
        e = pari(1)
        for i in range(len(lb)):
            if m >> i & 1:
                e = pari.lift(pari.Mod(e * lb[i], c["en"].Lpol))
        c["lelts"][m] = e
    c["lsig"] = {lsig(c, e): m for m, e in c["lelts"].items()}
    assert len(c["lsig"]) == 1 << len(lb), "the Hilbert symbols do not separate L(S_0, 2)"
    c["fprs"] = [pr for p in (2, d) for pr in pari.idealprimedec(F, p)]
    c["asetF"] = [pari.lift(pari.Mod(pari.subst(a, "t", c["theta"]), F.nf_get_pol())) for a in c["aset"]]
    c["ncl"] = None
    _w.update(c)
    return c


def lsig(c, x):
    pari, Lb = c["pari"], c["Lb"]
    t = [int(pari.nfeltsign(Lb, x)[0] < 0)]
    for a in c["aset"]:
        t += [int(pari.nfhilbert(Lb, x, a, pr) == -1) for pr in c["lprs"]]
    return tuple(t)


def lclass(c, x):
    """the class of x in L(S_0, 2) as a mask over the basis lb, checked to be x up to a square"""
    m = c["lsig"][lsig(c, x)]
    assert same_class(c["pari"], c["en"].Lnf, x, c["lelts"][m]), "not in L(S_0, 2)"
    return m


def rel_norm(c, g):
    pari, R = c["pari"], c["R"]
    return pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))


def norm_rows(c):
    """the linear system N(u) = z over F_2 for u in the basis fb of F(S_0, 2) and z in the basis lb of L(S_0, 2)"""
    if c["ncl"] is None:
        c["ncl"] = [lclass(c, rel_norm(c, b)) for b in c["fb"]]
    n = len(c["fb"])
    return [sum((c["ncl"][j] >> k & 1) << j for j in range(n)) for k in range(len(c["lb"]))]


def char_bits(c, r, q, x):
    """the characters of F^× of the formula at x with fixed choices: the 2-adic symbol at the first prime over 2, the
    sign at the second real place, the symbols (−q, x) at the aligned primes of degrees 1 and 2 over q"""
    pari, F = c["pari"], c["F"]
    order = prime_order(r)
    sg = int(int(pari.nfeltsign(F, x)[1]) < 0)
    sy = int(pari.nfhilbert(F, -q, x, order[0]) == -1) ^ int(pari.nfhilbert(F, -q, x, order[2]) == -1)
    return ell2_bit(c, r, x, q), sg, sy


def defect_job(qs):
    c = _w
    rows_sys = norm_rows(c)
    pari, F, Lb, en = c["pari"], c["F"], c["Lb"], c["en"]
    nl, nf = len(c["lb"]), len(c["fb"])
    out = []
    for q in qs:
        if not KK.eligible(c, q):
            continue
        r = KK.kappa_q(c, q, 1, keep=True)
        order = prime_order(r)
        xp = r["tab"][r["x"]][0]
        q1 = min(pari.idealprimedec(Lb, q), key=lambda p: int(p[3]))
        wb = [p for p in pari.idealprimedec(Lb, c["d"]) if int(p[2]) == 1][0]
        row = dict(q=q, kappa=r["kappa"], tq=r["tq"], P2=p_bits(c, q)[0], q3=int(q % 4 == 3), triv2=r["triv2"],
                   nu=int(pari.nfeltval(Lb, xp, wb)) % 2, x2=int(not r["tab"][r["x"]][1][0]))
        for key in ("zeta", "u", "N", "leg", "gs", "gr", "h"):
            row[key] = {}
        for i in (2, 3):
            g = normalized(c, generator(c, order[i]))
            nrm = rel_norm(c, g)
            z = lclass(c, pari.lift(pari.Mod(nrm * xp, en.Lpol)))
            sol = J.f2_solve(rows_sys, [z >> k & 1 for k in range(nl)], nf)
            assert sol is not None, (c["d"], q, i, z)
            row["zeta"][i] = z
            row["u"][i] = sol[0]
            row["N"][i] = [nonsq(pari, F, order[j], g, 2) for j in range(4) if j != i]
            row["leg"][i] = nonsq(pari, Lb, q1, pari.lift(pari.Mod(nrm * xp, en.Lpol)), 2)
            row["gs"][i] = [int(int(s) < 0) for s in pari.nfeltsign(F, g)]
            row["gr"][i] = char_bits(c, r, q, g)
            row["h"][i] = [int(pari.nfhilbert(F, g, a, W) == -1) for W in c["fprs"] for a in c["asetF"]]
            if i == 3:
                u = combine(pari, F, c["fb"], [sol[0] >> j & 1 for j in range(nf)])
                al = pari.lift(pari.Mod(g * u, F.nf_get_pol()))
                ok, even = Q.valid_alpha(en, (q,), r["fld"], al, xp)
                assert ok and even, (c["d"], q)
                row["Np"] = [nonsq(pari, F, order[j], al, 2) for j in range(3)]
                row["Rp"] = [ell2_bit(c, r, al, q), int(int(pari.nfeltsign(F, al)[1]) < 0),
                             int(int(pari.nfeltsign(F, al)[0]) < 0)]
        row["e"] = [char_bits(c, r, q, b) for b in c["fb"]]
        out.append(row)
    return out


def invariants(c):
    """the exact finite facts that the proof of proofs/inert-kappa.md uses, at d"""
    pari, F, Lb, en, d = c["pari"], c["F"], c["Lb"], c["en"], c["d"]
    out = {}
    bnr = pari.bnrinit(F, pari("[1, [1, 1]]"))
    out["h"] = int(F.bnf_get_no())
    out["h+"] = int(bnr[4][0])
    comp = pari.polcompositum(F.nf_get_pol(), pari(f"x^2 + {d}"))
    pol = pari.polredbest(comp[0])
    dF, dFK = int(pari.nfdisc(F.nf_get_pol())), int(pari.nfdisc(pol))
    out["FK unramified over F at finite places"] = abs(dFK) == dF * dF
    out["real signs of units"] = len({tuple(int(s) < 0 for s in pari.nfeltsign(F, u)) for u in c["units"]})
    ncl = norm_rows(c) and c["ncl"]
    out["N(units)"] = [lclass(c, rel_norm(c, u)) for u in c["units"]]
    out["N(basis of F(S_0, 2))"] = ncl

    def rank(vs):
        bs = []
        for v in vs:
            for b in bs:
                v = min(v, v ^ b)
            if v:
                bs.append(v)
        return len(bs)
    out["rank N(units)"], out["rank N(F(S_0, 2))"] = rank(out["N(units)"]), rank(ncl)
    r1 = len(pari.nfeltsign(F, pari(1)))
    sv = [sum(1 << i for i, s in enumerate(pari.nfeltsign(F, u)) if int(s) < 0) for u in list(c["units"]) + [-1]]
    out["h(F) and the units certified (bnfcertify)"] = int(pari.bnfcertify(F)) == 1
    out["h+ = h 2^r1 / #(signs of units)"] = out["h+"] == out["h"] << (r1 - rank(sv))
    span = {0}
    for v in ncl:
        span |= {x ^ v for x in span}
    xiE = c["xiE"]
    lsq = lambda x, pr: int(pari.nfislocalpower(Lb, pr, x, 2)) == 1  # noqa: E731
    good = []
    for m, e in c["lelts"].items():
        ex = pari.lift(pari.Mod(e * xiE, en.Lpol))
        if int(pari.nfeltsign(Lb, e)[0]) > 0 and all(lsq(e, pr) or lsq(ex, pr) for pr in c["lprs"]):
            good.append(m)
    out["xi_E trivial at the primes over 2, d"] = [lsq(xiE, pr) for pr in c["lprs"]]
    out["zeta locally in <xi_E>, positive"] = sorted(good)

    def loc_set(prs):
        if all(lsq(xiE, pr) for pr in prs):
            return None
        return {m for m, e in c["lelts"].items() if int(pari.nfeltsign(Lb, e)[0]) > 0
                and all(lsq(e, pr) or lsq(pari.lift(pari.Mod(e * xiE, en.Lpol)), pr) for pr in prs)}
    allowed = set(span)
    for p in (2, d):
        ps = loc_set([pr for pr in c["lprs"] if int(pr[0]) == p])
        out[f"classes in <xi_E> locally at {p}"] = None if ps is None else sorted(ps)
        if ps is not None:
            allowed &= ps
    allowed &= {m for m, e in c["lelts"].items() if int(pari.nfeltsign(Lb, e)[0]) > 0}
    out["allowed ζ for ĝ with equal real signs (in N F(S_0, 2), positive, in <xi_E> where xi_E is nonzero)"] = (
        sorted(allowed))
    out["_allowed"] = allowed
    out["class of xi_E"] = lclass(c, xiE)
    out["of these in N F(S_0, 2)"] = sorted(set(good) & span)
    mixed = []
    for p in pari("primes([3, 400])"):
        p = int(p)
        for pr in pari.idealprimedec(F, p):
            if int(pr[3]) == 1 and int(pr[2]) == 1:
                g = pari.lift(pari.nfbasistoalg(F, pari.bnfisprincipal(F, pr, 1)[1]))
                sg = [int(s) < 0 for s in pari.nfeltsign(F, g)]
                mixed.append((p, sg[0] != sg[1], int(pari.kronecker(-d, p))))
    out["degree 1 primes of F, prime norm p < 400: mixed signs iff (-d/p) = -1"] = (
        sum(m == (k == -1) for _, m, k in mixed), len(mixed))
    return out


def f2_system(cols, y, rng, nsamp=4000):
    """a solution of cols · x = y over F_2 found on a random sample of rows and checked on all rows, or None"""
    A = np.stack(cols, axis=1).astype(np.uint8)
    N = A.shape[0]
    sample = rng.choice(N, min(N, nsamp), replace=False)
    x = f2_solve(A[sample], y[sample].astype(np.uint8))
    if x is None or not (((A @ x) % 2) == y).all():
        return None
    return x


def defect(a):
    """the exact formula of proofs/inert-kappa.md at the normalized generator of the other prime of degree 2, times the
    element u of F(S_0, 2) that makes it admissible, at every eligible q of [QLO, QHI]"""
    rng = np.random.default_rng(5)
    for d in a.d:
        t0 = time.time()
        qs = KK.qlist(d, a.qlo, a.qhi)
        with get_context("spawn").Pool(a.workers, initializer=dwinit, initargs=(d,)) as pool:
            rows = []
            for out in pool.imap_unordered(defect_job, KK.chunks(qs, a.chunk)):
                rows += out
        rows.sort(key=lambda r: r["q"])
        c = dwinit(d)
        inv = invariants(c)
        N, nf, nl = len(rows), len(c["fb"]), len(c["lb"])
        print(f"d = {d}, q in [{a.qlo}, {a.qhi}]: {N} eligible q, {len(qs)} inert; wall {time.time() - t0:.0f} s on "
              f"{a.workers} workers")
        allowed = inv.pop("_allowed")
        for k_, v in inv.items():
            print(f"  {k_}: {v}")
        col = lambda f: np.array([f(r) for r in rows], dtype=np.int64)  # noqa: E731
        kap, tq = col(lambda r: r["kappa"]), col(lambda r: r["tq"])
        P2, q3 = col(lambda r: r["P2"]), col(lambda r: r["q3"])
        assert (tq == 1 - P2).all()
        qm8 = col(lambda r: r["q"] % 8)
        for i in (2, 3):
            z = col(lambda r: r["zeta"][i])
            vals, cnt = np.unique(z, return_counts=True)
            print(f"  prime {i} (degree 2, {'aligned' if i == 2 else 'other'}): class of N(ĝ)ξ'' in L(S_0, 2): "
                  + ", ".join(f"{int(v)}: {int(n)}" for v, n in zip(vals, cnt)))
        z3 = col(lambda r: r["zeta"][3])
        xiEc = inv["class of xi_E"]
        print(f"  ĝ admissible (class 0) at {int((z3 == 0).sum())} of {N} q; class 0 or ξ_E at "
              f"{int(((z3 == 0) | (z3 == xiEc)).sum())}")
        uspan = {0}
        for v in inv["N(units)"]:
            uspan |= {x ^ v for x in uspan}
        inu = np.array([int(v) in uspan for v in z3])
        inu2 = np.array([int(v) in uspan or int(v) ^ xiEc in uspan for v in z3])
        print(f"  ζ is the norm of a unit of F (a unit η with ĝη admissible exists) at {int(inu.sum())} of {N} q; "
              f"norm of a unit times ξ_E at {int(inu2.sum())}")
        sgn_eq = col(lambda r: int(r["gs"][3][0] == r["gs"][3][1]))
        print(f"  ĝ has the same sign at the two real places at {int(sgn_eq.sum())} of {N} q")
        obs = {int(v) for v in z3[sgn_eq == 1]}
        print(f"  classes ζ at the q with equal signs: {sorted(obs)}, inside the allowed set: {obs <= allowed}")
        assert obs <= allowed
        assert all(int(v) == 0 for v in z3[sgn_eq == 1]) or len(allowed) > 1
        N30, N31, N32 = (col(lambda r, j=j: r["N"][3][j]) for j in range(3))
        R2, Rs1, sym = (col(lambda r, j=j: r["gr"][3][j]) for j in range(3))
        assert (sym == (N30 ^ N32)).all(), "the symbols at the aligned primes are not N30 + N32"
        leg = col(lambda r: r["leg"][3])
        assert ((N30 ^ N31) == ((qm8 % 4 == 1).astype(np.int64) ^ leg)).all(), "N30 + N31 is not [q = 1 mod 4] + leg(ζ)"
        E = np.stack([col(lambda r, j=j: r["e"][j][0] ^ r["e"][j][1] ^ r["e"][j][2]) for j in range(nf)], axis=1)
        U = np.stack([col(lambda r, j=j: r["u"][3] >> j & 1) for j in range(nf)], axis=1)
        phi_u = (U * E).sum(axis=1) % 2
        pred = (tq ^ R2 ^ Rs1 ^ N30 ^ N32 ^ phi_u)
        bad = np.nonzero(pred != kap)[0]
        assert len(bad) == 0, [rows[i]["q"] for i in bad[:10]]
        gam = leg ^ phi_u
        print(f"  exact formula κ = [H ∉ 2E] + R_2 + R_s + N_3@0 + N_3@2 + Σ_j u_j(ζ) Φ(b_j): failures 0 of {N}; "
              f"the fit of the page, κ = P_2 + [q ≡ 3 mod 4] + N_3@1 + N_3@2 + R_s,3@1 + R_2,3, holds at "
              f"{int((gam == 0).sum())} of {N} q (correction Γ = leg(ζ) + Σ u_j Φ(b_j) is 1 at {int(gam.sum())})")
        print(f"  controls: exact formula without Γ fails at {int(((pred ^ phi_u) != kap).sum())} q; without the term "
              f"of the points H at {int((pred ^ tq != kap).sum())}; without R_2 at {int((pred ^ R2 != kap).sum())}; "
              f"without the sign term at {int((pred ^ Rs1 != kap).sum())}; with N_3@1 in place of N_3@0 at "
              f"{int((pred ^ N30 ^ N31 != kap).sum())}")
        one = np.ones(N, dtype=np.int64)
        prods = [U[:, j] * E[:, j] for j in range(nf)]
        names = ["1", "P2", "q3", "N3@1", "N3@2", "Rs3@1", "R2_3", "leg(ζ)"] + [f"u{j}·Φ(b{j})" for j in range(nf)]
        cols = [one, P2, q3, N31, N32, Rs1, R2, leg] + prods
        x = f2_system(cols, kap, rng)
        assert x is not None, "no exact F_2 fit with the correction"
        print("  exact F_2 fit of κ on [1, P_2, q3, N_3@1, N_3@2, R_s,3@1, R_2,3, leg(ζ), u_j Φ(b_j)]: terms "
              + " + ".join(nm for nm, v in zip(names, x) if v) + f"; solved on 4000 q, holds at all {N}")
        x0 = f2_system(cols[:7], kap, rng)
        print("  the same without leg(ζ) and the products: "
              + ("exact" if x0 is not None else "no solution"))
        xs = f2_system(cols, rng.permutation(kap), rng)
        print("  shuffled κ on the same columns: " + ("exact fit found" if xs is not None else "no solution"))
        assert xs is None
        Np = [col(lambda r, j=j: r["Np"][j]) for j in range(3)]
        Rp2, Rps1, Rps0 = (col(lambda r, j=j: r["Rp"][j]) for j in range(3))
        assert (Rps0 == Rps1).all(), "the generator times u has different signs at the real places"
        assert (Np[0] ^ Np[1] == (qm8 % 4 == 1).astype(np.int64)).all()
        pcols = [one, P2, q3, Np[1], Np[2], Rps1, Rp2]
        pnames = ["1", "P2", "q3", "N'3@1", "N'3@2", "R's3@1", "R'2_3"]
        xp_ = np.array([0, 1, 1, 1, 1, 1, 1])
        assert (np.stack(pcols, axis=1) @ xp_ % 2 == kap).all(), "the fit is not exact for the normalized ĝ' = ĝ u"
        tot = np.stack(pcols[1:], axis=1).sum(axis=1) % 2
        drops = ", ".join(f"{nm} {int((tot ^ pcols[i] != kap).sum())}" for i, nm in enumerate(pnames) if i)
        print("  affine fit with the normalized generator ĝ' = ĝ u(ζ), N(ĝ')ξ'' a square: κ = "
              + " + ".join(nm for nm, v in zip(pnames, xp_) if v) + f", exact at all {N} q; failures with one term "
              f"dropped: {drops}")
        xps = f2_system(pcols, rng.permutation(kap), rng)
        assert xps is None
        print("  shuffled κ on the same columns: no solution")
        xc = f2_system([one, P2], tq, rng)
        assert xc is not None
        print("  control, [H ∉ 2E] on [1, P_2]: exact " + " + ".join(nm for nm, v in zip(["1", "P2"], xc) if v))
        zb = {k_: col(lambda r, k_=k_: r["zeta"][3] >> k_ & 1) for k_ in range(nl)}
        hb = [col(lambda r, j=j: r["h"][3][j]) for j in range(len(rows[0]["h"][3]))]
        gsb = [col(lambda r, j=j: r["gs"][3][j]) for j in range(len(rows[0]["gs"][3]))]
        flag = [col(lambda r: r["x2"]), col(lambda r: r["nu"])]
        fq = [flag[0] * (qm8 == v).astype(np.int64) for v in (1, 3, 5, 7)]
        qb = [(qm8 >> 1) & 1, (qm8 >> 2) & 1]
        rcols = [one] + hb + gsb + flag + fq + qb
        okz = [f2_system(rcols, zb[k_], rng) is not None for k_ in range(nl)]
        print(f"  the {nl} coordinates of ζ are F_2-affine in the {len(rcols) - 1} local bits of ĝ (Hilbert symbols "
              f"with {len(c['aset'])} elements of L at the primes of F over 2 and d, signs at the real places), the "
              f"flags of ξ'' at 2 and d with q mod 8: {okz}")
        assert all(okz)
        var = [k_ for k_ in range(nl) if 0 < zb[k_].sum() < N]
        if var:
            kz = f2_system(rcols, rng.permutation(zb[var[0]]), rng)
            print("  control, a shuffled non-constant coordinate of ζ on the same bits: "
                  + ("fit found" if kz is not None else "no solution"))
            assert kz is None
        else:
            print("  ζ = 0 at every q: no coordinate to shuffle")
        print(f"  d = {d}: {time.time() - t0:.0f} s", flush=True)


def scan_job(qs):
    c = _w
    out = []
    for q in qs:
        if not KK.eligible(c, q):
            continue
        row, bits = features(c, q)
        out.append((row, bits))
    return out


def dump_line(d, row, bits):
    return (f"{d} {row['q']} {row['kappa']} {row['l2']} {row['li']} {row['sp']} {row['tq']} {row['aligned']} "
            f"{row['in2E']} {row['odd']} " + " ".join(str(b) for b in bits))


def scan(a):
    for d in a.d:
        t0 = time.time()
        qs = KK.qlist(d, a.qlo, a.qhi)
        with get_context("spawn").Pool(a.workers, initializer=winit, initargs=(d,)) as pool:
            rows = []
            for out in pool.imap_unordered(scan_job, KK.chunks(qs, a.chunk)):
                rows += out
        rows.sort(key=lambda t: t[0]["q"])
        c = winit(d)
        names = bit_names(c)
        with open(a.dump, "a") as fh:
            fh.write(f"# d {d} q [{a.qlo}, {a.qhi}] bits: " + " ".join(names) + "\n")
            for row, bits in rows:
                fh.write(dump_line(d, row, bits) + "\n")
        n = len(rows)
        k1 = sum(r[0]["kappa"] for r in rows)
        print(f"d = {d}, q in [{a.qlo}, {a.qhi}]: {n} eligible q, {len(names)} bits, κ = 1 at {k1} "
              f"({100 * k1 / max(1, n):.2f}%); wall {time.time() - t0:.0f} s on {a.workers} workers", flush=True)


def load(prefix, d):
    """the dumps of d: names, κ and its terms, the bits (q64 replaced by the bits 1 to 5 of q)"""
    rows, names = [], None
    for line in open(f"{prefix}_{d}.txt"):
        if line.startswith("#"):
            names = line.split("bits:")[1].split()
            continue
        rows.append(line.split())
    arr = np.array(rows, dtype=np.int64)
    assert arr.shape[0] and (arr[:, 0] == d).all()
    q = arr[:, 1]
    meta = dict(q=q, kappa=arr[:, 2], l2=arr[:, 3], li=arr[:, 4], sp=arr[:, 5], tq=arr[:, 6], aligned=arr[:, 7],
                in2E=arr[:, 8], odd=arr[:, 9])
    assert (meta["kappa"] == (meta["l2"] ^ meta["li"] ^ meta["sp"] ^ meta["tq"])).all()
    raw = arr[:, 10:]
    assert raw.shape[1] == len(names), (raw.shape, len(names))
    cols, out_names = [], []
    for j, nm in enumerate(names):
        if nm == "q64":
            assert (raw[:, j] == q % 64).all()
            for b in range(1, 6):
                cols.append((q >> b) & 1)
                out_names.append(f"qb{b}")
        else:
            cols.append(raw[:, j])
            out_names.append(nm)
    bits = np.stack(cols, axis=1).astype(np.uint8)
    assert bits.max() <= 1
    return meta, bits, out_names


def classes_of(bits, idx):
    """the joint value of the columns idx as one integer per q"""
    key = np.zeros(bits.shape[0], dtype=np.int64)
    for j in idx:
        key = key * 2 + bits[:, j]
    return key


def class_counts(key, y):
    u, inv = np.unique(key, return_inverse=True)
    n = np.bincount(inv)
    k = np.bincount(inv, weights=y).astype(np.int64)
    return u, n, k


def wh_z(chi, df):
    if df < 1:
        return 0.0
    return ((chi / df) ** (1 / 3) - (1 - 2 / (9 * df))) / math.sqrt(2 / (9 * df))


def chi2_stat(n, k, minn=10):
    """χ² of the shares against one common share, classes with n < minn pooled; returns (χ², df, classes used)"""
    N, K = n.sum(), k.sum()
    p = K / N
    big = n >= minn
    nn, kk = list(n[big]), list(k[big])
    rn, rk = n[~big].sum(), k[~big].sum()
    if rn >= minn:
        nn.append(rn)
        kk.append(rk)
    nn, kk = np.array(nn, dtype=float), np.array(kk, dtype=float)
    chi = float((((kk - nn * p) ** 2) / (nn * p * (1 - p))).sum())
    return chi, len(nn) - 1, len(nn)


def purity(n, k):
    return float(np.maximum(k, n - k).sum() / n.sum())


def group_stats(key, y, shuf):
    u, n, k = class_counts(key, y)
    chi, df, used = chi2_stat(n, k)
    pur = purity(n, k)
    nulls = []
    for yy in shuf:
        _, n2, k2 = class_counts(key, yy)
        nulls.append(purity(n2, k2))
    mu, sd = float(np.mean(nulls)), float(np.std(nulls)) or 1e-9
    big = n >= 30
    pure = int(((k == 0) | (k == n))[big].sum())
    return dict(m=len(u), avg=n.sum() / len(u), chi=chi, df=df, z=wh_z(chi, df), pur=pur, null=mu, zp=(pur - mu) / sd,
                pure=pure, big=int(big.sum()), lo=float((k / n)[big].min()) if big.any() else float("nan"),
                hi=float((k / n)[big].max()) if big.any() else float("nan"))


def pack(col):
    pad = (-len(col)) % 64
    v = np.packbits(np.concatenate([col, np.zeros(pad, dtype=col.dtype)]).astype(np.uint8))
    return v.view(np.uint64)


def subset_scan(bits, y, maxsize=3, anyfn=False, names=None, top=3):
    """over all sets of at most `maxsize` columns: the largest |z| of the correlation of y with the parity of the set
    (anyfn False), or the largest χ² (df = 2^size − 1) of y against the joint value (anyfn True)"""
    N, nb = bits.shape
    P = [pack(bits[:, j]) for j in range(nb)]
    Y = pack(y)
    ones = np.uint64(0xFFFFFFFFFFFFFFFF)
    valid = pack(np.ones(N, dtype=np.uint8))
    pc = lambda v: int(np.bitwise_count(v).sum())  # noqa: E731
    best = []
    import itertools as it
    for size in range(1, maxsize + 1):
        for S in it.combinations(range(nb), size):
            if not anyfn:
                par = P[S[0]].copy()
                for j in S[1:]:
                    par ^= P[j]
                c = pc((par ^ Y) & valid)
                z = abs(N - 2 * c) / math.sqrt(N)
                best.append((z, S))
            else:
                chi = 0.0
                p = y.sum() / N
                for pat in range(1 << size):
                    m = valid.copy()
                    for t, j in enumerate(S):
                        m &= P[j] if pat >> t & 1 else ~P[j] & ones
                    n_ = pc(m)
                    if n_ == 0:
                        continue
                    k_ = pc(m & Y)
                    chi += (k_ - n_ * p) ** 2 / (n_ * p * (1 - p))
                best.append((chi, S))
    best.sort(reverse=True)
    return best[:top], len(best)


def f2_solve(A, b):
    """a solution x of A x = b over F_2 by elimination, or None"""
    n, m = A.shape
    M = np.concatenate([A, b[:, None]], axis=1).astype(np.uint8)
    r, pivs = 0, []
    for c in range(m):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0:
            continue
        p = piv[0] + r
        M[[r, p]] = M[[p, r]]
        rows = np.nonzero(M[:, c])[0]
        rows = rows[rows != r]
        M[rows] ^= M[r]
        pivs.append(c)
        r += 1
        if r == n:
            break
    if M[r:, m].any():
        return None
    x = np.zeros(m, dtype=np.uint8)
    for i, c in enumerate(pivs):
        x[c] = M[i, m]
    return x


def affine_fit(bits, names, y, cols, sample, drop_first=()):
    """is y an F_2-affine function of the columns `cols`? solved on `sample` rows and checked on all rows; then the
    columns are dropped one at a time (those of `drop_first` first) while the system stays solvable"""
    one = np.ones((bits.shape[0], 1), dtype=np.uint8)

    def solve(cs):
        A = np.concatenate([bits[:, [names.index(c) for c in cs]], one], axis=1)
        x = f2_solve(A[sample], y[sample])
        return x, (None if x is None else float((((A @ x) % 2) == y).mean()))

    x, fit = solve(cols)
    if x is None:
        return None
    keep = list(cols)
    for c in list(drop_first) + [c for c in cols if c not in drop_first]:
        trial = [k for k in keep if k != c]
        if solve(trial)[0] is not None:
            keep = trial
    x, fit = solve(keep)
    return keep, [c for c, v in zip(keep + ["1"], x) if v], fit


def quad_fit(bits, names, y, linear, products, rng, drop=()):
    """is y a function of F_2-degree at most 2 of the columns: the affine function of `linear` plus the products of a
    column of products[0] with a column of products[1]? Solved on a random sample of twice the number of unknowns
    and checked at every row; then the columns of `drop` are dropped one at a time while the system stays solvable"""
    N = bits.shape[0]
    pa, pb = products
    prod = [(bits[:, names.index(a)] & bits[:, names.index(b)]) for a in pa for b in pb]
    lin_all = [np.ones(N, dtype=np.uint8)] + [bits[:, names.index(c)] for c in linear]
    sample = rng.choice(N, min(N, 2 * (len(prod) + len(lin_all)) + 500), replace=False)
    pm = np.stack(prod, axis=1) if prod else np.zeros((N, 0), dtype=np.uint8)

    def solve(cs):
        A = np.concatenate([np.stack([np.ones(N, dtype=np.uint8)] + [bits[:, names.index(c)] for c in cs], axis=1), pm],
                           axis=1)
        x = f2_solve(A[sample], y[sample])
        if x is None:
            return None, None
        return x, float((((A @ x) % 2) == y).mean())

    x, fit = solve(linear)
    if x is None:
        return None
    keep = list(linear)
    for c in drop:
        trial = [k for k in keep if k != c]
        if solve(trial)[0] is not None:
            keep = trial
    x, fit = solve(keep)
    return [c for c in keep if c in drop], fit, len(sample), pm.shape[1] + len(keep) + 1


GROUPS = {
    "P_E": lambda nm: [x for x in nm if x.startswith("P") and x[1:].isdigit()],
    "P_E + q mod 64": lambda nm: [x for x in nm if x.startswith("P") and x[1:].isdigit() or x.startswith("qb")],
    "L quad at 𝔮_1": lambda nm: [x for x in nm if x.startswith("L") and x.endswith("@1") and "4" not in x],
    "L quad at 𝔮_2": lambda nm: [x for x in nm if x.startswith("L") and x.endswith("@2") and "4" not in x],
    "L quad at 𝔮_1, 𝔮_2": lambda nm: [x for x in nm if x.startswith("L") and "4" not in x],
    "L quartic": lambda nm: [x for x in nm if x.startswith("L4")],
    "F quad aligned deg 1": lambda nm: [x for x in nm if x.startswith("F") and x.endswith("@a1") and "4" not in x],
    "F quad other deg 1": lambda nm: [x for x in nm if x.startswith("F") and x.endswith("@b1") and "4" not in x],
    "F quad aligned deg 2": lambda nm: [x for x in nm if x.startswith("F") and x.endswith("@a2") and "4" not in x],
    "F quad other deg 2": lambda nm: [x for x in nm if x.startswith("F") and x.endswith("@b2") and "4" not in x],
    "F quartic aligned": lambda nm: [x for x in nm if x.startswith("F4")],
    "spin": lambda nm: [x for x in nm if x.startswith("spin") or x == "eps@2"],
    "F generators of the primes over q": lambda nm: [x for x in nm if x.startswith("Fspin")],
    "F normalized generators": lambda nm: [x for x in nm if x.startswith("Nspin")],
    "q mod 64 + spin": lambda nm: [x for x in nm if x.startswith("qb") or x.startswith("spin") or x == "eps@2"],
}


def show_table(meta, bits, names, cols, targets, minn=1):
    idx = [names.index(c) for c in cols]
    key = classes_of(bits, idx)
    u = np.unique(key)
    print("    class (" + ", ".join(cols) + ")  count  " + "  ".join(f"share {t}" for t in targets))
    for v in u:
        sel = key == v
        lab = format(int(v), f"0{len(idx)}b")
        shares = "  ".join(f"{100 * meta[t][sel].mean():7.2f}%" for t in targets)
        print(f"    {lab:>12}  {int(sel.sum()):6d}  {shares}")


def test(a):
    rng = np.random.default_rng(11)
    secs = set(a.sections.split(","))
    for d in a.d:
        t0 = time.time()
        meta, bits, names = load(a.dump, d)
        N = len(meta["q"])
        q = meta["q"]
        i2 = names.index("P2")
        assert (meta["tq"][q % 4 == 3] == 1 - bits[q % 4 == 3, i2]).all()
        assert (meta["tq"][q % 4 == 1] == 0).all()
        print(f"d = {d}: {N} eligible q in [{q.min()}, {q.max()}], {bits.shape[1]} bits; share of κ = 1 "
              f"{100 * meta['kappa'].mean():.2f}%; [H ∉ 2E] = 1 at {100 * meta['tq'].mean():.2f}%")
        um, cm = np.unique(meta["odd"], return_counts=True)
        print("  parity of v(α) at the primes of F over q, order (aligned deg 1, other deg 1, aligned deg 2, other "
              "deg 2): " + ", ".join(f"{format(int(m), '04b')[::-1]}: {int(c)}" for m, c in zip(um, cm)))
        shuf = [rng.permutation(meta["kappa"]) for _ in range(20)]
        S3 = meta["l2"] ^ meta["li"] ^ meta["sp"]
        targets = {"κ": meta["kappa"], "ℓ_2 + [α<0] + symbols (α-free)": S3, "[H ∉ 2E] (control, governed)": meta["tq"],
                   "shuffled κ (control)": shuf[0]}
        print("  per group: classes m, mean count, χ² test of one common share (z of Wilson–Hilferty), purity "
              "Σ max(k, n−k)/N against the mean of 20 shuffles (z), classes (n ≥ 30) with share exactly 0 or 1, "
              "range of the shares (n ≥ 30)")
        for tname, y in targets.items():
            print(f"  target {tname}")
            for gname, fn in GROUPS.items():
                cols = fn(names)
                if not cols:
                    continue
                idx = [names.index(c) for c in cols]
                key = classes_of(bits, idx)
                ysh = shuf if tname != "shuffled κ (control)" else shuf[1:]
                g = group_stats(key, y, ysh)
                print(f"    {gname:24s} {len(cols):2d} bits, m = {g['m']:6d}, mean {g['avg']:8.1f}, χ²/df "
                      f"{g['chi'] / max(1, g['df']):6.3f} (z {g['z']:+5.1f}), purity {g['pur']:.4f} vs {g['null']:.4f} "
                      f"(z {g['zp']:+5.1f}), pure classes {g['pure']}/{g['big']}, shares "
                      f"[{100 * g['lo']:.1f}, {100 * g['hi']:.1f}]%")
        print("  the classes of the first group, with the share of κ = 1 and of the governed control [H ∉ 2E]:")
        show_table(meta, bits, names, ["P2", "P3", "qb1", "qb2"], ["kappa", "tq"])
        small = classes_of(bits, [names.index(c) for c in ("P2", "P3", "qb1", "qb2")])
        gk = group_stats(small, meta["kappa"], shuf)
        gt = group_stats(small, meta["tq"], shuf)
        gs = group_stats(small, shuf[0], shuf[1:])
        assert gt["pur"] == 1.0 and gt["pure"] == gt["big"] >= 6, "the governed control is not detected"
        assert abs(gs["zp"]) < 4 and gs["pure"] == 0, "the shuffled control is detected"
        print(f"  controls on these {gt['m']} classes: [H ∉ 2E] has purity 1 and share 0 or 1 in {gt['pure']} of "
              f"{gt['big']} classes (detected); shuffled κ has purity {gs['pur']:.4f} (z {gs['zp']:+.1f}), "
              f"{gs['pure']} pure classes (not detected); κ has purity {gk['pur']:.4f} (z {gk['zp']:+.1f}), "
              f"{gk['pure']} pure classes")
        print("  spin (π_q / 𝔮_2) and its normalizations against κ: share of κ = 1 where the bit is 0 / 1, z of the "
              "correlation")
        for nm in [x for x in names if x.startswith("spin") or x == "eps@2"]:
            b = bits[:, names.index(nm)].astype(bool)
            if not b.any() or b.all():
                print(f"    {nm:12s} bit = 1 at {100 * b.mean():5.2f}%; constant")
                continue
            k0, k1 = meta["kappa"][~b].mean(), meta["kappa"][b].mean()
            pk = meta["kappa"].mean()
            nb = int(b.sum())
            z = (meta["kappa"][b].sum() - nb * pk) / math.sqrt(nb * pk * (1 - pk) * (1 - nb / len(b)))
            print(f"    {nm:12s} bit = 1 at {100 * b.mean():5.2f}%; κ = 1: {100 * k0:.2f}% / {100 * k1:.2f}%, "
                  f"z {z:+.2f}")
        pools = {
            "governed bits (P_E, q, L and F symbols and quartic bits, L spin)":
                [k for k, x in enumerate(names) if not x.startswith(("Fspin", "Nspin"))],
            "governed bits + normalized generator symbols":
                [k for k, x in enumerate(names) if not x.startswith("Fspin")],
            "all bits, with the generator symbols of PARI": list(range(len(names))),
        }
        for pname, idx in (pools.items() if "scans" in secs else ()):
            sub = bits[:, idx]
            snames = [names[k] for k in idx]
            for anyfn, nsh in ((False, 3), (True, 1)):
                if anyfn and pname.startswith("all"):
                    continue
                y = meta["kappa"]
                res, nsub = subset_scan(sub, y, 3, anyfn)
                nulls = [subset_scan(sub, shuf[i], 3, anyfn)[0][0][0] for i in range(nsh)]
                kind = "χ² of κ against the joint value" if anyfn else "|z| of the correlation with a parity"
                print(f"  {pname}: all {nsub} sets of at most 3 of {len(idx)} bits, {kind}: largest "
                      + ", ".join(f"{v:.2f} at {[snames[j] for j in S]}" for v, S in res)
                      + f"; for {nsh} shuffle(s) of κ: " + ", ".join(f"{v:.2f}" for v in nulls))
                if pname.startswith("governed bits ("):
                    ctl = subset_scan(sub, meta["tq"], 3, anyfn)[0][0][0]
                    assert ctl > 3 * max(nulls)
                    print(f"    control [H ∉ 2E]: largest {ctl:.2f} (detected)")
        if "fits" in secs:
            sample = rng.choice(N, min(N, 4000), replace=False)
            gnames = [names[k] for k in pools["governed bits (P_E, q, L and F symbols and quartic bits, L spin)"]]
            cnames = [x for x in names if not x.startswith("Fspin")]
            nsp = [x for x in names if x.startswith("Nspin")]
            invol = ["Nspin0@1", "Nspin1@0", "Nspin2@3", "Nspin3@2"]
            cross = [x for x in nsp if x not in invol]
            pq = [x for x in gnames if x.startswith(("P", "qb"))]
            print("  exact F_2-affine fits (solved on 4000 random q, checked at every q; columns dropped while "
                  "solvable, the symbols of generators first, then the governed bits other than P_E and q):")
            for label, y, cols, firsts in (
                    ("[H ∉ 2E], governed bits (control)", meta["tq"], gnames, ()),
                    ("shuffled κ, all canonical bits (control)", shuf[0], cnames, ()),
                    ("κ, governed bits", meta["kappa"], gnames, ()),
                    ("κ, governed + generator symbols of the pairs swapped by the conjugation of F/L", meta["kappa"],
                     gnames + invol, invol),
                    ("κ, governed + generator symbols of the other pairs", meta["kappa"], gnames + cross, cross),
                    ("κ, governed + all normalized generator symbols", meta["kappa"], cnames, nsp)):
                first = list(firsts) + [c for c in cols if c not in pq and c not in firsts]
                out = affine_fit(bits, names, y.astype(np.uint8), cols, sample, first)
                if out is None:
                    print(f"    {label}: no solution")
                else:
                    keep, terms, fit = out
                    print(f"    {label}: exact at {100 * fit:.4f}% of the {N} q: " + " + ".join(terms))
                if "control" in label and "shuffled" in label:
                    assert out is None
                if label.startswith("[H"):
                    assert out is not None and out[2] == 1.0
            rbits = [x for x in names if x.startswith(("Rd", "Rs", "R2_", "qb"))]
            fbits = [x for x in names if x.startswith("F") and "@" in x and not x.startswith(("F4", "Fspin"))]
            print(f"  exact F_2-quadratic fits: affine in all canonical bits plus the {len(rbits) * len(fbits)} "
                  f"products of a ray class or q bit with a symbol of an element of F(S_0, 2) (solved on twice as "
                  f"many q as unknowns, checked at every q; the symbols of generators dropped while solvable):")
            for label, y, lin, dr in (
                    ("[H ∉ 2E], governed bits (control)", meta["tq"], gnames, ()),
                    ("shuffled κ, all canonical bits (control)", shuf[0], cnames, ()),
                    ("κ, governed bits", meta["kappa"], gnames, ()),
                    ("κ, governed bits + normalized generator symbols", meta["kappa"], cnames, nsp)):
                out = quad_fit(bits, names, y.astype(np.uint8), lin, (rbits, fbits), rng, dr)
                if out is None:
                    print(f"    {label}: no solution")
                else:
                    keep, fit, ns, nu = out
                    print(f"    {label}: exact at {100 * fit:.4f}% of the {N} q ({nu} unknowns, {ns} q used); "
                          f"generator symbols needed: {keep if dr else 'none'}")
                if "shuffled" in label:
                    assert out is None
                if label.startswith("[H"):
                    assert out is not None and out[1] == 1.0
            solv = []
            for nm in nsp:
                out = quad_fit(bits, names, bits[:, names.index(nm)].astype(np.uint8), gnames, (rbits, fbits), rng)
                solv.append(nm if out is not None else "")
            yes = ", ".join(x for x in solv if x) or "none"
            print("    generator symbols that are themselves exact quadratic functions of the governed bits: " + yes
                  + "; not: " + ", ".join(x for x in nsp if x not in solv))
        gov = pools["governed bits (P_E, q, L and F symbols and quartic bits, L spin)"]
        if "scans" in secs:
            vals, nul = {}, []
            for k, nm in enumerate(names):
                if nm.startswith("Nspin"):
                    y = bits[:, k]
                    vals[nm] = subset_scan(bits[:, gov], y, 2, True)[0][0][0]
                    nul.append(subset_scan(bits[:, gov], rng.permutation(y), 2, True)[0][0][0])
            print("  the normalized generator symbols as targets, largest χ² (df 3) against the joint value of at "
                  f"most 2 governed bits (for a shuffle of each: {min(nul):.1f} to {max(nul):.1f}): "
                  + ", ".join(f"{nm} {v:.1f}" for nm, v in vals.items()))
        print(f"  d = {d}: {time.time() - t0:.0f} s", flush=True)


def nwinit(d):
    """dwinit with the data of the normalization of a generator: the units by their signs, the totally positive units,
    the primes of F over d, the classes of L(S_0, 2) that are positive with square norm, and a unit with a given norm"""
    c = dwinit(d)
    pari, F, Lb, en = c["pari"], c["F"], c["Lb"], c["en"]
    pol = F.nf_get_pol()
    units = c["units"]
    sv = lambda x: tuple(int(int(s) < 0) for s in pari.nfeltsign(F, x))  # noqa: E731
    tab, upos, elts = {}, [], {}
    for e in range(1 << len(units)):
        x = pari(1)
        for i, u in enumerate(units):
            if e >> i & 1:
                x = pari.lift(pari.Mod(x * u, pol))
        elts[e] = x
        tab.setdefault(sv(x), e)
        if e and sv(x) == (0, 0):
            upos.append(e)
    dprs = list(c["prd"])
    pis = []
    if len(dprs) == 4:
        for wa in [p for p in dprs if int(p[2]) == 2]:
            for wb in [p for p in dprs if int(p[2]) == 1]:
                pis.append(totpos_in(c, tab, elts, generator_of(c, pari.idealmul(F, wa, wb))))
    dp = [pr for pr in c["lprs"] if int(pr[0]) == d]
    pos, sq, even = {}, {}, {}
    for m, e in c["lelts"].items():
        pos[m] = int(pari.nfeltsign(Lb, e)[0]) > 0
        sq[m] = bool(pari.issquare(pari.norm(pari.Mod(e, en.Lpol))))
        even[m] = all(int(pari.nfeltval(Lb, e, pr)) % 2 == 0 for pr in dp)
    Z = sorted(m for m in c["lelts"] if pos[m] and sq[m])
    unit_of = {}
    for e in [0] + upos:
        unit_of.setdefault(lclass(c, rel_norm(c, elts[e])), e)
    c["beta"] = nu_beta(c) if pis else None
    c.update(xiEc=lclass(c, c["xiE"]), sgn_tab=tab, sgn_elts=elts, upos=upos, pis=pis, Z=Z,
             Zeven=[m for m in Z if even[m]], Zodd=[m for m in Z if not even[m]], unit_of=unit_of,
             mix=next((e for s, e in tab.items() if s[0] != s[1]), None))
    _w.update(c)
    return c


def nu_beta(c):
    """the least class β of L(S_0, 2) that is orthogonal at w_2 to the image of E^(D)(Q_2)/2 for D = 1, 3, 5, 7 and
    not orthogonal at the primes over d to the image of E(Q_d)/2 (the sum of the two symbols at w_a, w_b is nonzero):
    then ν(ξ'') = [β is a nonsquare at the prime of L of degree 2 over q]"""
    import inert_256_fit as FIT
    pari, Lb, d = c["pari"], c["Lb"], c["d"]
    _, a4, a6, _ = FIT.setup(pari, d)
    rng = random.Random(3)
    w2 = [p_ for p_ in c["lprs"] if int(p_[0]) == 2][0]
    dp = [p_ for p_ in c["lprs"] if int(p_[0]) == d]
    l2 = [g for D in (1, 3, 5, 7) for g in FIT.local_image(pari, Lb, a4, a6, D, 2, rng)]
    ld = [g for D in (1, 4) for g in FIT.local_image(pari, Lb, a4, a6, D, d, rng)]
    assert len(l2) == 4 and len(ld) == 2
    for m in sorted(c["lelts"]):
        e = c["lelts"][m]
        if m and all(int(pari.nfhilbert(Lb, g, e, w2)) == 1 for g in l2) and all(
                int(pari.nfhilbert(Lb, g, e, dp[0])) * int(pari.nfhilbert(Lb, g, e, dp[1])) == -1 for g in ld):
            return m
    raise AssertionError("no β")


def generator_of(c, ideal):
    pari, F = c["pari"], c["F"]
    return pari.lift(pari.nfbasistoalg(F, pari.bnfisprincipal(F, ideal, 1)[1]))


def totpos_in(c, tab, elts, x):
    pari, F = c["pari"], c["F"]
    s = tuple(int(int(v) < 0) for v in pari.nfeltsign(F, x))
    return pari.lift(pari.Mod(x * elts[tab[s]], F.nf_get_pol()))


def totpos(c, x):
    """x times the unit that makes it totally positive; KeyError if the signs of x are not those of a unit"""
    return totpos_in(c, c["sgn_tab"], c["sgn_elts"], x)


def times(c, x, y):
    return c["pari"].lift(c["pari"].Mod(x * y, c["F"].nf_get_pol()))


def gen_row(c, r, q, order, xp, g, pi=0):
    """the normalization of the totally positive generator g of the other prime of degree 2: the class ζ of N(g) ξ'',
    the factor that makes ζ trivial or ξ_E (a totally positive generator of the primes over d where ξ'' has odd
    valuation at d, a unit where the class is the norm of a unit), and the bits of the fit at the result"""
    pari, F, en = c["pari"], c["F"], c["en"]
    out = dict(pre=dict(N=[nonsq(pari, F, order[j], g, 2) for j in range(3)], R2=ell2_bit(c, r, g, q)))
    w2 = [pr for pr in c["fprs"] if int(pr[0]) == 2]
    if len(w2) == 2:
        sym = [[int(pari.nfhilbert(F, g, a, W) == -1) for a in c["asetF"][5:]] for W in w2]
        out["bk"] = [x ^ y for x, y in zip(*sym)]
        out["bk1"] = sym[0]
    g, out["fac"], out["z0"] = circ(c, xp, g, pi)
    z = lclass(c, pari.lift(pari.Mod(rel_norm(c, g) * xp, en.Lpol)))
    xp2 = xp if z == 0 else pari.lift(pari.Mod(xp * c["xiE"], en.Lpol))
    ok, even = Q.valid_alpha(en, (q,), r["fld"], g, xp2)
    out.update(z=z, adm=int(ok and even), N=[nonsq(pari, F, order[j], g, 2) for j in range(3)],
               rs=[int(int(s) < 0) for s in pari.nfeltsign(F, g)], R2=ell2_bit(c, r, g, q))
    return out


def circ(c, xp, g, pi=0):
    """the generator g° of Theorem 5 of proofs/inert-kappa-3.md from the totally positive generator g: g times a
    totally positive generator of a prime over each prime of L over d where ξ'' has odd valuation at d, times the unit
    whose norm class is ζ at d = 19; returns g°, the factor ("1", "pi", "eta") and the class ζ of g"""
    pari, en = c["pari"], c["en"]
    z0 = lclass(c, pari.lift(pari.Mod(rel_norm(c, g) * xp, en.Lpol)))
    fac = "1"
    if z0 in c["Zodd"]:
        g = totpos(c, times(c, g, c["pis"][pi]))
        fac = "pi"
    z1 = lclass(c, pari.lift(pari.Mod(rel_norm(c, g) * xp, en.Lpol)))
    if z1 in c["Zeven"] and z1 not in (0, c["xiEc"]):
        g = times(c, g, c["sgn_elts"][c["unit_of"][z1]])
        fac = "eta"
    return g, fac, z0


def normal_job(qs):
    c = _w
    pari, F, Lb = c["pari"], c["F"], c["Lb"]
    out = []
    for k, q in enumerate(qs):
        if not KK.eligible(c, q):
            continue
        r = KK.kappa_q(c, q, 1, keep=True)
        order = prime_order(r)
        xp = r["tab"][r["x"]][0]
        wb = [p for p in pari.idealprimedec(Lb, c["d"]) if int(p[2]) == 1][0]
        nu = int(pari.nfeltval(Lb, xp, wb)) % 2
        g0 = totpos(c, generator(c, order[3]))
        row = dict(q=q, kappa=r["kappa"], tq=r["tq"], P2=p_bits(c, q)[0], q3=int(q % 4 == 3), nu=nu,
                   x2=int(not r["tab"][r["x"]][1][0]), triv2=r["triv2"])
        row["g"] = gen_row(c, r, q, order, xp, g0)
        if c["beta"] is not None:
            q2 = [pr for pr in pari.idealprimedec(Lb, q) if int(pr[3]) == 2][0]
            row["nub"] = nonsq(pari, Lb, q2, c["lelts"][c["beta"]], 2)
        row["h"] = [int(pari.nfhilbert(F, g0, a, W) == -1) for W in c["fprs"] for a in c["asetF"]]
        lq = sorted(pari.idealprimedec(Lb, q), key=lambda p_: int(p_[3]))
        gv = list(p_bits(c, q)) + [q % 64 >> j & 1 for j in range(6)]
        gv += [nonsq(pari, Lb, pr, x, 2) for x in c["lb"] for pr in lq]
        gv += [nonsq(pari, F, pr, x, 2) for x in c["fb"] for pr in order]
        row["gov"] = gv
        if c["mix"] is not None:
            gm = times(c, g0, c["sgn_elts"][c["mix"]])
            row["mixed"] = dict(N=[nonsq(pari, F, order[j], gm, 2) for j in range(3)],
                                rs=[int(int(s) < 0) for s in pari.nfeltsign(F, gm)], R2=ell2_bit(c, r, gm, q))
        if k % 4 == 0:
            row["alt"] = [gen_row(c, r, q, order, xp, times(c, g0, c["sgn_elts"][e])) for e in c["upos"][:3]]
        if c["pis"] and nu and k % 4 == 1:
            row["pis"] = [gen_row(c, r, q, order, xp, g0, i) for i in range(len(c["pis"]))]
        out.append(row)
    return out


def normal(a):
    """the fit of proofs/inert-kappa.md at the normalized generator of proofs/inert-kappa-3.md: g a totally positive
    generator of the other prime of degree 2, times a totally positive generator of a prime over each of the two
    primes of L over d where ξ'' has odd valuation at d (d = 43, 163), times the unit with norm class 8 where
    N(g) ξ'' is 8 (d = 19)"""
    rng = np.random.default_rng(7)
    for d in a.d:
        t0 = time.time()
        qs = KK.qlist(d, a.qlo, a.qhi)
        with get_context("spawn").Pool(a.workers, initializer=nwinit, initargs=(d,)) as pool:
            rows = []
            for out in pool.imap_unordered(normal_job, KK.chunks(qs, a.chunk)):
                rows += out
        rows.sort(key=lambda r: r["q"])
        if a.dump:
            with open(a.dump.replace("{d}", str(d)), "w") as f:
                json.dump(rows, f)
        c = nwinit(d)
        N = len(rows)
        print(f"d = {d}, q in [{a.qlo}, {a.qhi}]: {N} eligible q, {len(qs)} inert; wall {time.time() - t0:.0f} s on "
              f"{a.workers} workers")
        print(f"  classes of L(S_0, 2) positive with N_(L/Q) a square: {c['Z']}; even valuation at the primes over d: "
              f"{c['Zeven']}; odd: {c['Zodd']}; class of xi_E: {c['xiEc']}; totally positive units mod squares: "
              f"{len(c['upos']) + 1} of {1 << len(c['units'])}; unit with norm class z: {c['unit_of']}")
        cnt = {}
        for r in rows:
            k = (r["nu"], r["g"]["z0"], r["g"]["fac"], r["g"]["z"])
            cnt[k] = cnt.get(k, 0) + 1
        print("  (ν(ξ''), class ζ of N(g) ξ'' for the totally positive g, factor applied, class after): count")
        for k, v in sorted(cnt.items()):
            print(f"    {k}: {v}")
        assert all(r["g"]["z"] in (0, c["xiEc"]) and r["g"]["z"] in c["Zeven"] for r in rows)
        assert all(r["g"]["z0"] in c["Zeven"] + c["Zodd"] for r in rows)
        assert all((r["g"]["z0"] in c["Zodd"]) == bool(r["nu"]) for r in rows)
        assert all(r["g"]["adm"] for r in rows)
        if c["beta"] is not None:
            nb = sum(r["nub"] == r["nu"] for r in rows)
            print(f"  ν(ξ'') = [β is a nonsquare at the prime of L of degree 2 over q] for β = class {c['beta']} "
                  f"= {c['lelts'][c['beta']]} (L = Q(t)): equal at {nb} of {N} q; ν(ξ'') = 1 at "
                  f"{sum(r['nu'] for r in rows)} q")
            assert nb == N
        print(f"  the generator after the factor is admissible (N(α) ≡ ξ'' or ξ_E ξ'' by nffactor, even valuation "
              f"outside S by idealfactor) at {sum(r['g']['adm'] for r in rows)} of {N} q")
        col = lambda f: np.array([f(r) for r in rows], dtype=np.int64)  # noqa: E731
        kap, P2, q3 = col(lambda r: r["kappa"]), col(lambda r: r["P2"]), col(lambda r: r["q3"])
        N1, N2 = col(lambda r: r["g"]["N"][1]), col(lambda r: r["g"]["N"][2])
        Rs, R2 = col(lambda r: r["g"]["rs"][1]), col(lambda r: r["g"]["R2"])
        assert (col(lambda r: r["g"]["rs"][0]) == 0).all() and (Rs == 0).all(), "not totally positive"
        pred = (P2 + q3 + N1 + N2 + Rs + R2) % 2
        bad = np.nonzero(pred != kap)[0]
        assert len(bad) == 0, [rows[i]["q"] for i in bad[:10]]
        print(f"  κ = P_2 + [q ≡ 3 mod 4] + N_3@1(g) + N_3@2(g) + R_s(g) + R_2(g) at the normalized g: failures 0 of "
              f"{N} q; R_s(g) = 0 at every q (g totally positive)")
        terms = dict(P2=P2, q3=q3, N31=N1, N32=N2, R2=R2)
        drops = ", ".join(f"{k_} {int((pred ^ v != kap).sum())}" for k_, v in terms.items())
        print(f"  controls, failures with one term dropped: {drops}")
        pre = [r for r in rows if r["g"]["fac"] != "1"]
        if pre:
            pp = np.array([(r["P2"] + r["q3"] + r["g"]["pre"]["N"][1] + r["g"]["pre"]["N"][2] + r["g"]["pre"]["R2"])
                           % 2 != r["kappa"] for r in pre])
            print(f"  control, the totally positive g without the factor: fit fails at {int(pp.sum())} of {len(pre)} q "
                  f"where a factor is needed")
        if "bk" in rows[0]["g"]:
            gens = [r["g"] for r in rows] + [g_ for r in rows for g_ in r.get("alt", [])]
            tgt = np.array([int(g_["z0"] != 0) for g_ in gens])
            both = np.array([g_["bk"] for g_ in gens])
            one = np.array([g_["bk1"] for g_ in gens])
            fails = [int((both[:, k] != tgt).sum()) for k in range(both.shape[1])]
            alone = [int((one[:, k] != tgt).sum()) for k in range(one.shape[1])]
            print(f"  the bit b(g) = [ζ(g) = 8] against (N(g), t + k)_(w_2) = (g, t + k)_(W_1) + (g, t + k)_(W_2),"
                  f" k = -4..4, at {len(gens)} generators (every q, and the 3 others at every 4th q): failures per k: "
                  f"{fails}; against (g, t + k)_(W_1) alone: {alone}")
            assert fails[0] == 0 and 0 < min(fails[k] for k in range(len(fails)) if fails[k]) < len(gens)
            print("  " + line2_check(c))
        mx = [r for r in rows if "mixed" in r]
        if mx:
            mm = np.array([(r["P2"] + r["q3"] + r["mixed"]["N"][1] + r["mixed"]["N"][2] + r["mixed"]["rs"][1]
                            + r["mixed"]["R2"]) % 2 != r["kappa"] for r in mx])
            m1 = [r for r in mx if r["nu"] == 0]
            mm0 = np.array([(r["P2"] + r["q3"] + r["mixed"]["N"][1] + r["mixed"]["N"][2] + r["mixed"]["rs"][1]
                             + r["mixed"]["R2"]) % 2 != r["kappa"] for r in m1])
            print(f"  control, a generator with unequal real signs (g times a unit of signs (1, 0)): fit fails at "
                  f"{int(mm.sum())} of {len(mx)} q ({int(mm0.sum())} of {len(m1)} where ν(ξ'') = 0)")
        alts = [(r, g_) for r in rows for g_ in r.get("alt", [])]
        if alts:
            ab = sum((r["P2"] + r["q3"] + g_["N"][1] + g_["N"][2] + g_["rs"][1] + g_["R2"]) % 2 != r["kappa"]
                     for r, g_ in alts)
            assert ab == 0 and all(g_["adm"] and g_["z"] in (0, c["xiEc"]) for _, g_ in alts)
            print(f"  the other totally positive generators g ε, ε a totally positive unit not a square (3 per q at "
                  f"every 4th q): {len(alts)} generators, normalized the same way, admissible, fit failures {ab}")
        ps = [(r, g_) for r in rows for g_ in r.get("pis", [])]
        if ps:
            pb = sum((r["P2"] + r["q3"] + g_["N"][1] + g_["N"][2] + g_["rs"][1] + g_["R2"]) % 2 != r["kappa"]
                     for r, g_ in ps)
            assert pb == 0 and all(g_["adm"] for _, g_ in ps)
            print(f"  the four choices of the pair of primes over d (W_a, W_b) at the {len(ps) // len(c['pis'])} q "
                  f"with ν(ξ'') = 1 of every 4th q: {len(ps)} generators, admissible, fit failures {pb}")
        cols = [np.ones(N, dtype=np.int64), P2, q3, N1, N2, R2]
        xs = f2_system(cols, rng.permutation(kap), rng)
        assert xs is None
        print("  shuffled κ on the same columns: no solution")
        if a.share:
            share(rows, c, d, rng)
        print(f"  d = {d}: {time.time() - t0:.0f} s", flush=True)


def line2_check(c):
    """the image of E^(D)(Q_2)/2 in L_(w_2)^×/□ for the four classes D = 1, 3, 5, 7 of −q mod squares: it is a line, and
    the Hilbert symbol with t − 4 is 1 on it and −1 on the class 8"""
    import inert_256_fit as FIT
    pari, Lb = c["pari"], c["Lb"]
    _, a4, a6, Lpol = FIT.setup(pari, c["d"])
    assert str(Lpol) == str(c["en"].Lpol)
    w2 = [p_ for p_ in c["lprs"] if int(p_[0]) == 2][0]
    a0 = pari("t - 4")
    rng = random.Random(3)
    m8 = c["lelts"][8]
    out = {}
    for D in (1, 3, 5, 7):
        gens = FIT.local_image(pari, Lb, a4, a6, D, 2, rng)
        assert len(gens) == 1
        out[D] = (int(pari.nfhilbert(Lb, gens[0], a0, w2)), int(pari.nfhilbert(Lb, gens[0], m8, w2)))
    assert all(v == (1, -1) for v in out.values()) and int(pari.nfhilbert(Lb, m8, a0, w2)) == -1
    return (f"L = Q(t), t^3 + ({a4}) t + ({a6}) = 0: the image of E^(D)(Q_2)/2 is spanned by one class for "
            f"D = 1, 3, 5, 7; its symbols (with t − 4, with the class 8) at w_2 are {out}; (class 8, t − 4)_(w_2) = -1")


def share(rows, c, d, rng):
    """N_3@1(g) and N_3@2(g) of the normalized generator, and their sum, against the governed bits: P_j, q mod 64, the
    quadratic symbols of L(S_0, 2) at the primes of L over q, those of F(S_0, 2) at the primes of F over q, and the
    ray class bits of g (its 2-adic symbol and its Hilbert symbols at the primes over 2 and d)"""
    N = len(rows)
    nl, nf = len(c["lb"]), len(c["fb"])
    gv = np.array([r["gov"] for r in rows], dtype=np.int64)
    off = [0, 5, 11, 11 + 2 * nl, 11 + 2 * nl + 4 * nf]
    pj, q64, lb_, fb_ = (gv[:, off[i]:off[i + 1]] for i in range(4))
    ray = np.array([[r["g"]["R2"]] + r["h"] for r in rows], dtype=np.int64)
    N1, N2 = (np.array([r["g"]["N"][j] for r in rows], dtype=np.int64) for j in (1, 2))
    kap = np.array([r["kappa"] for r in rows], dtype=np.int64)
    G = (kap + N1 + N2) % 2
    groups = {"P_2..P_6": pj, "q mod 64": q64, "P_j, q mod 64": np.concatenate([pj, q64], 1),
              "L(S_0,2) at q_1, q_2": lb_, "F(S_0,2) at the four primes": fb_, "ray class bits of g": ray}
    targets = {"N_3@1": N1, "N_3@2": N2, "N_3@1 + N_3@2": (N1 + N2) % 2, "κ": kap,
               "κ + N_3@1 + N_3@2 (governed, control)": G}
    shuf = [rng.permutation(N1) for _ in range(20)]
    cell = [[int(((N1 == i) & (N2 == j)).sum()) for j in (0, 1)] for i in (0, 1)]
    ex = [[(cell[i][0] + cell[i][1]) * (cell[0][j] + cell[1][j]) / N for j in (0, 1)] for i in (0, 1)]
    chi = sum((cell[i][j] - ex[i][j]) ** 2 / ex[i][j] for i in (0, 1) for j in (0, 1))
    n2 = rng.permutation(N2)
    cs = [[int(((N1 == i) & (n2 == j)).sum()) for j in (0, 1)] for i in (0, 1)]
    es = [[(cs[i][0] + cs[i][1]) * (cs[0][j] + cs[1][j]) / N for j in (0, 1)] for i in (0, 1)]
    chis = sum((cs[i][j] - es[i][j]) ** 2 / es[i][j] for i in (0, 1) for j in (0, 1))
    print(f"  the pair (N_3@1, N_3@2): counts {cell}, χ² of independence {chi:.2f} (df 1; shuffled N_3@2: {chis:.2f})")
    print(f"  equidistribution of the symbols of the normalized generator (N = {N}): shares of 1: "
          + ", ".join(f"{k_} {100 * v.mean():.2f}%" for k_, v in targets.items()))
    print("  χ² of one common share over the classes of a group (z of Wilson–Hilferty; groups of at most 12 bits), "
          "then the largest parity of at most 3 bits of the group (z) with the largest for a shuffle of the target")
    for gname, M in groups.items():
        for tname, y in targets.items():
            if M.shape[1] <= 12:
                g = group_stats(classes_of(M, range(M.shape[1])), y, shuf)
                head = f"χ² z {g['z']:+5.1f} (m = {g['m']}), purity z {g['zp']:+5.1f}"
            else:
                head = "χ² not used (more than 12 bits)"
            top, _ = subset_scan(M, y, 3)
            nul = subset_scan(M, rng.permutation(y), 3)[0][0][0]
            print(f"    {gname:28s} {tname:40s} {head}; parity |z| {top[0][0]:.2f} (shuffle {nul:.2f})")
    pool = np.concatenate([pj, q64, lb_, fb_], 1)
    names = ([f"P{j}" for j in range(2, 7)] + [f"q64.{j}" for j in range(6)] + [f"L{i}@q{k}" for i in range(nl)
             for k in (1, 2)] + [f"F{i}@{k}" for i in range(nf) for k in range(4)])
    print(f"  any function of at most 3 governed bits ({pool.shape[1]} bits: P_j, q mod 64, the symbols of L(S_0,2) "
          "and F(S_0,2) at the primes over q): the largest χ² of the target against the joint value (df 7), purity "
          "of that triple, and the largest χ² for a shuffle of the target")
    for tname, y in targets.items():
        top, _ = subset_scan(pool, y, 3, True)
        chi, S = top[0]
        _, n_, k_ = class_counts(classes_of(pool, S), y)
        nul = subset_scan(pool, rng.permutation(y), 3, True)[0][0][0]
        print(f"    {tname:40s} χ² {chi:9.1f} at {[names[j] for j in S]}, purity {purity(n_, k_):.4f}; "
              f"shuffle {nul:.1f}")
    return dict(kap=kap, G=G, N1=N1, N2=N2)


def share_part(a):
    """share() on the rows of the dumps of --part normal at d, several ranges together"""
    rng = np.random.default_rng(13)
    for d in a.d:
        t0 = time.time()
        rows = []
        for f in a.dumps:
            with open(f.replace("{d}", str(d))) as fh:
                rows += json.load(fh)
        rows.sort(key=lambda r: r["q"])
        c = nwinit(d)
        print(f"d = {d}: {len(rows)} eligible q in [{rows[0]['q']}, {rows[-1]['q']}] from {len(a.dumps)} dump(s)")
        share(rows, c, d, rng)
        print(f"  d = {d}: {time.time() - t0:.0f} s", flush=True)


def over(c, W, pr):
    """does the prime W of F lie over the prime pr of L"""
    pari = c["pari"]
    if int(W[0]) != int(pr[0]):
        return False
    a = pari.lift(pari.subst(pari.lift(pari.nfbasistoalg(c["Lb"], pr[1])), "t", c["theta"]))
    return int(pari.nfeltval(c["F"], a, W)) > 0


def rel_trace(c, g):
    pari, R = c["pari"], c["R"]
    return pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, g)))


def phi_at(c, g, pr):
    """(Tr_{F/L} g, −ξ_E N_{F/L} g) at the prime pr of L: the local term of Theorem 6 of proofs/inert-kappa-4.md"""
    pari = c["pari"]
    return int(pari.nfhilbert(c["Lb"], rel_trace(c, g), -c["xiE"] * rel_norm(c, g), pr) == -1)


def phi_real(c, g):
    """the same at the real place of L: 1 iff g is negative at both real places of F"""
    s = [int(int(v) < 0) for v in c["pari"].nfeltsign(c["F"], g)]
    return int(all(s))


def f2_independent(vecs):
    """indices of a maximal independent subset of the integers vecs (bit vectors), greedily"""
    basis, idx = {}, []
    for i, v in enumerate(vecs):
        w = v
        while w:
            h = w.bit_length() - 1
            if h not in basis:
                basis[h] = w
                idx.append(i)
                break
            w ^= basis[h]
    return idx


def bits_int(row):
    return int("".join(str(int(b)) for b in row), 2) if len(row) else 0


def local_table(c, pr, seed):
    """the group V = ∏_(W | pr) F_W^×/□ (the units, at the primes over 2), by Hilbert symbols with test elements: a
    basis of global elements a_k, test functionals (W_j, t_j), the matrix M of the symbols, and the table T of
    φ_pr = (Tr g, −ξ_E N g)_pr on all 2^m classes (g_e = ∏ a_k^e_k, times a square if Tr g_e = 0)"""
    pari, F = c["pari"], c["F"]
    rng = random.Random(seed)
    zk = list(F.nf_get_zk())
    pol = F.nf_get_pol()
    Ws = [W for W in c["fprs"] if over(c, W, pr)]
    p = int(pr[0])

    def rnd():
        return pari.lift(sum(rng.randint(-6, 6) * zk[i] for i in range(len(zk))))

    pool = []
    while len(pool) < 50:
        a = rnd()
        if a != 0 and (p != 2 or all(int(pari.nfeltval(F, a, W)) == 0 for W in Ws)):
            pool.append(a)
    if p != 2:
        pool += [generator_of(c, W) for W in Ws]
    tests = pool + [rnd() for _ in range(30)]
    funcs = [(W, t) for W in Ws for t in tests]
    X = np.array([[int(pari.nfhilbert(F, a, t, W) == -1) for (W, t) in funcs] for a in pool], dtype=np.int64)
    cols = f2_independent([bits_int(X[:, j]) for j in range(X.shape[1])])
    Xc = X[:, cols]
    rws = f2_independent([bits_int(Xc[i]) for i in range(Xc.shape[0])])
    m = len(cols)
    assert len(rws) == m
    M = Xc[rws]
    T = np.zeros(1 << m, dtype=np.int64)
    seen = set()
    for e in range(1 << m):
        g = pari(1)
        for k in range(m):
            if e >> k & 1:
                g = times(c, g, pool[rws[k]])
        if rel_trace(c, g) == 0:
            g = times(c, g, times(c, pool[0], pool[0]))
        key = bits_int((np.array([e >> k & 1 for k in range(m)]) @ M) % 2)
        assert key not in seen
        seen.add(key)
        T[key] = phi_at(c, g, pr)
    return dict(pr=pr, Ws=Ws, funcs=[funcs[j] for j in cols], basis=[pool[i] for i in rws], M=M, T=T, m=m, pol=pol)


def chi_bits(c, tab, g):
    pari, F = c["pari"], c["F"]
    return [int(pari.nfhilbert(F, g, t, W) == -1) for W, t in tab["funcs"]]


def anf(T, m):
    """the algebraic normal form of the table T over F_2: the list of the monomials (bit masks of the variables)"""
    A = T.copy()
    for i in range(m):
        for s in range(1 << m):
            if s >> i & 1:
                A[s] ^= A[s ^ (1 << i)]
    return [s for s in range(1 << m) if A[s]]


def r2_bit(c, g, D):
    pari, F = c["pari"], c["F"]
    if c["d"] == 19:
        return int(pari.nfhilbert(F, D, g, pari.idealprimedec(F, 2)[0]) == -1)
    return B.ell2(c["en"], dict(F=F, R=c["R"], theta=c["theta"]), c["xiE"], False, g, D, c["zc"])


def swinit(d):
    """nwinit with the tables of the local terms at the primes of L over 2 and d, and the functionals of R_2 for the
    four classes D = 1, 3, 5, 7 of −q mod 8 on the basis of the group at 2"""
    c = nwinit(d)
    c["tabs"] = [local_table(c, pr, 11 + i) for i, pr in enumerate(c["lprs"])]
    for t in c["tabs"]:
        t["wi"] = [i for i, W in enumerate(c["fprs"]) if over(c, W, t["pr"])]
    t2 = next(t for t in c["tabs"] if int(t["pr"][0]) == 2)
    c["lam"] = {}
    for D in (1, 3, 5, 7):
        r = np.array([r2_bit(c, a, D) for a in t2["basis"]], dtype=np.int64)
        lam = f2_solve(t2["M"].astype(np.uint8), r.astype(np.uint8))
        assert lam is not None
        c["lam"][D] = lam
    c["tabs_b"] = [local_table(c, t["pr"], 101 + i) for i, t in enumerate(c["tabs"])]
    c["bids"] = [c["pari"].idealstar(c["F"], c["pari"].idealhnf(c["F"], 2 ** k * d), 1) for k in (1, 2, 3, 4)]
    _w.update(c)
    return c


def ray_bits(c, g):
    """the bits of the discrete logarithm of g in (O_F / 2^k d)^×, k = 1..4: e_i mod 2 where the cyclic factor is even,
    and (e_i div 2) mod 2 where 4 divides it"""
    pari = c["pari"]
    out = []
    for bid in c["bids"]:
        cyc = [int(x) for x in bid.bid_get_cyc()]
        lg = [int(x) for x in pari.ideallog(c["F"], g, bid)]
        out.append([e % 2 for e, n in zip(lg, cyc) if n % 2 == 0] + [e // 2 % 2 for e, n in zip(lg, cyc) if n % 4 == 0])
    return out


def table_sum(c, g, tabs):
    return sum(int(t["T"][bits_int(chi_bits(c, t, g))]) for t in tabs) % 2


def spin_vals(c, g, order):
    """N_3@2(g), the sum of the local terms of Theorem 6 computed directly and from the tables, for a generator g of the
    ideal"""
    pari, F = c["pari"], c["F"]
    n2 = nonsq(pari, F, order[2], g, 2)
    pr = phi_real(c, g)
    return dict(N2=n2, direct=(sum(phi_at(c, g, t["pr"]) for t in c["tabs"]) + pr) % 2,
                tab=(table_sum(c, g, c["tabs"]) + pr) % 2, tab_b=(table_sum(c, g, c["tabs_b"]) + pr) % 2, real=pr)


def spin_job(qs):
    c = _w
    pari, F, Lb = c["pari"], c["F"], c["Lb"]
    out = []
    for k, q in enumerate(qs):
        if not KK.eligible(c, q):
            continue
        r = KK.kappa_q(c, q, 1, keep=True)
        assert bool(r["triv2"]) == (c["d"] == 19)
        order = prime_order(r)
        xp = r["tab"][r["x"]][0]
        wb = [p for p in pari.idealprimedec(Lb, c["d"]) if int(p[2]) == 1][0]
        nu = int(pari.nfeltval(Lb, xp, wb)) % 2
        g0 = totpos(c, generator(c, order[3]))
        g, fac, z0 = circ(c, xp, g0)
        z = lclass(c, pari.lift(pari.Mod(rel_norm(c, g) * xp, c["en"].Lpol)))
        xp2 = xp if z == 0 else pari.lift(pari.Mod(xp * c["xiE"], c["en"].Lpol))
        row = dict(q=q, kappa=r["kappa"], P2=p_bits(c, q)[0], q3=int(q % 4 == 3), nu=nu, fac=fac,
                   N=[nonsq(pari, F, order[j], g, 2) for j in range(3)],
                   rs=[int(int(s) < 0) for s in pari.nfeltsign(F, g)], R2=ell2_bit(c, r, g, q),
                   adm=int(all(Q.valid_alpha(c["en"], (q,), r["fld"], g, xp2))))
        row["R2t"] = r2_bit(c, g, KK.class_rep(q))
        row["chi"] = [chi_bits(c, t, g) for t in c["tabs"]]
        row["phi"] = [phi_at(c, g, t["pr"]) for t in c["tabs"]]
        row["phi0"] = [int(pari.nfhilbert(Lb, rel_trace(c, g), rel_norm(c, g), t["pr"]) == -1) for t in c["tabs"]]
        row["phir"] = phi_real(c, g)
        row["tb"] = (table_sum(c, g, c["tabs_b"]) + row["phir"]) % 2
        row["sg"] = [int(pari.nfhilbert(F, g, rel_trace_abs(c, g) - g, W) == -1) for W in c["fprs"]]
        row["lw"] = [nonsq(pari, F, W, g, 2) for W in c["fprs"]]
        row["ray"] = ray_bits(c, g)
        lq = sorted(pari.idealprimedec(Lb, q), key=lambda p_: int(p_[3]))
        gv = list(p_bits(c, q)) + [q % 64 >> j & 1 for j in range(6)]
        gv += [nonsq(pari, Lb, pr, x, 2) for x in c["lb"] for pr in lq]
        gv += [nonsq(pari, F, pr, x, 2) for x in c["fb"] for pr in order]
        row["gov"] = gv
        h1 = circ(c, xp, times(c, g0, c["sgn_elts"][c["upos"][0]]))[0]
        row["alt1"] = dict(N=[nonsq(pari, F, order[j], h1, 2) for j in range(3)], R2=ell2_bit(c, r, h1, q),
                           chi=[chi_bits(c, t, h1) for t in c["tabs"]], ray=ray_bits(c, h1),
                           ts=table_sum(c, h1, c["tabs"]), real=phi_real(c, h1))
        if k % 4 == 0:
            ups = [times(c, g0, c["sgn_elts"][e]) for e in c["upos"][:3]]
            row["alt"] = [spin_vals(c, circ(c, xp, h)[0], order) for h in ups]
            es = range(1, min(6, 1 << len(c["units"])))
            row["any"] = [spin_vals(c, times(c, g0, c["sgn_elts"][e]), order) for e in es]
        out.append(row)
    return out


def rel_trace_abs(c, g):
    """Tr_{F/L} g as an element of F"""
    pari = c["pari"]
    return pari.lift(pari.Mod(pari.subst(rel_trace(c, g), "t", c["theta"]), c["F"].nf_get_pol()))


def spin(a):
    """Theorem 6 and 7 of proofs/inert-kappa-4.md at every eligible q of [QLO, QHI]: N_3@2(g°) as the sum of the local
    terms (Tr g, −ξ_E N g)_v at the places of L over 2, d, ∞, directly and from the tables; κ = G + N_3@1"""
    for d in a.d:
        t0 = time.time()
        qs = KK.qlist(d, a.qlo, a.qhi)
        with get_context("spawn").Pool(a.workers, initializer=swinit, initargs=(d,)) as pool:
            rows = []
            for out in pool.imap_unordered(spin_job, KK.chunks(qs, a.chunk)):
                rows += out
        rows.sort(key=lambda r: r["q"])
        if a.dump:
            with open(a.dump.replace("{d}", str(d)), "w") as f:
                json.dump(rows, f)
        c = swinit(d)
        N = len(rows)
        print(f"d = {d}, q in [{a.qlo}, {a.qhi}]: {N} eligible q, {len(qs)} inert; wall {time.time() - t0:.0f} s on "
              f"{a.workers} workers")
        for t in c["tabs"]:
            mon = anf(t["T"], t["m"])
            names = ["".join(f"x{k}" for k in range(t["m"]) if s_ >> k & 1) or "1" for s_ in mon]
            print(f"  place of L over {int(t['pr'][0])} (e = {int(t['pr'][2])}), {len(t['Ws'])} prime(s) of F "
                  f"(e, f) = {[(int(W[2]), int(W[3])) for W in t['Ws']]}: group of order 2^{t['m']}, φ = "
                  + " + ".join(names) + " over F_2, x_k = [(g, t_k)_W = -1] (degree "
                  f"{max(bin(s_).count('1') for s_ in mon)})")
        for t in c["tabs"]:
            m, T_, M_ = t["m"], t["T"], t["M"]
            sb = [rel_trace_abs(c, x_) - x_ for x_ in t["basis"]]
            bad = 0
            for i in range(m):
                for j in range(i + 1, m):
                    lhs = (int(T_[bits_int((M_[i] + M_[j]) % 2)]) + int(T_[bits_int(M_[i])]) + int(T_[bits_int(M_[j])])
                           + int(T_[0])) % 2
                    rhs = sum(int(c["pari"].nfhilbert(c["F"], t["basis"][i], sb[j], W) == -1) for W in t["Ws"]) % 2
                    bad += lhs != rhs
            print(f"  place over {int(t['pr'][0])} (e = {int(t['pr'][2])}): φ(1) = {int(T_[0])}; φ(gh) + φ(g) + φ(h) + "
                  f"φ(1) = Σ_(W | v) (g, σh)_W on all {m * (m - 1) // 2} pairs of basis elements: mismatches {bad}")
        print(f"  generators g°: ν(ξ'') = 1 at {sum(r['nu'] for r in rows)}; factor applied: "
              + ", ".join(f"{f_} {sum(r['fac'] == f_ for r in rows)}" for f_ in ("1", "pi", "eta"))
              + f"; admissible at {sum(r['adm'] for r in rows)} of {N}")
        n2 = np.array([r["N"][2] for r in rows])
        n1 = np.array([r["N"][1] for r in rows])
        dsum = np.array([(sum(r["phi"]) + r["phir"]) % 2 for r in rows])
        tsum = np.array([(sum(int(t["T"][bits_int(chi)]) for t, chi in zip(c["tabs"], r["chi"])) + r["phir"]) % 2
                         for r in rows])
        tb = np.array([r["tb"] for r in rows])
        assert (dsum == n2).all() and (tsum == n2).all() and (tb == n2).all()
        print(f"  N_3@2(g°) = Σ_v (Tr g°, −ξ_E N g°)_v over the places over 2, d, ∞: failures 0 of {N} q; by the "
              f"tables of the group at each place (two independent choices of the basis): failures 0 and 0; the term "
              f"at ∞ is 0 at {sum(r['phir'] == 0 for r in rows)} q (g° totally positive)")
        phis = np.array([r["phi"] for r in rows])
        print("  share of the local terms = 1: "
              + ", ".join(f"{100 * phis[:, i].mean():.1f}%" for i in range(phis.shape[1]))
              + f"; of N_3@2: {100 * n2.mean():.1f}%")
        odd = [i for i, t in enumerate(c["tabs"]) if int(t["pr"][0]) != 2]
        if d in (11, 19, 67):
            ok = all((r["phi"][i] + 1 + r["lw"][c["tabs"][i]["wi"][0]]) % 2 == 0 for r in rows for i in odd)
            assert ok
            print(f"  d = {d}, F/L ramified at both primes over d: the term at w is 1 + [g° nonsquare mod W] at "
                  f"{N} of {N} q, both w")
        else:
            ok = all(r["phi"][i] == r["sg"][c["tabs"][i]["wi"][0]] for r in rows for i in odd)
            assert ok
            print(f"  d = {d}, F/L split at both primes over d: the term at w is (g°, σg°)_W, W | w, at {N} of {N} "
                  f"q, both w")
        if d == 19:
            w2 = [i for i, t in enumerate(c["tabs"]) if int(t["pr"][0]) == 2][0]
            assert all(r["phi"][w2] == r["sg"][c["tabs"][w2]["wi"][0]] for r in rows)
            print(f"  d = 19, F/L split at w_2: the term at w_2 is (g°, σg°)_(W_1) at {N} of {N} q")
        a1 = [r["alt1"] for r in rows]
        assert all((r["P2"] + r["q3"] + v["R2"] + v["ts"] + v["real"] + v["N"][1]) % 2 == r["kappa"] and
                   (v["ts"] + v["real"] + v["N"][2]) % 2 == 0 for r, v in zip(rows, a1))
        print(f"  second choice of the generator (g_0 ε, ε the first totally positive unit that is not a square, "
              f"normalized): κ = G + N_3@1 and N_3@2 = Σ_v φ_v from the tables hold at {N} of {N} q; "
              f"N_3@1 changes at {sum(v['N'][1] != r['N'][1] for r, v in zip(rows, a1))}, N_3@2 at "
              f"{sum(v['N'][2] != r['N'][2] for r, v in zip(rows, a1))} q")
        alt = [v for r in rows for v in r.get("alt", [])]
        anyv = [v for r in rows for v in r.get("any", [])]
        for v in alt + anyv:
            assert v["N2"] == v["direct"] == v["tab"] == v["tab_b"]
        print(f"  other generators: {len(alt)} normalized g° ε (ε totally positive units) and {len(anyv)} generators "
              f"g_0 u of every sign pattern (the term at ∞ is 1 at {sum(v['real'] for v in anyv)} of them): "
              f"N_3@2 = Σ_v (direct, tables): failures 0")
        lam = {D: [int(x) for x in l_] for D, l_ in c["lam"].items()}
        t2 = next(i for i, t in enumerate(c["tabs"]) if int(t["pr"][0]) == 2)
        r2 = np.array([int(np.dot(lam[KK.class_rep(r["q"])], r["chi"][t2]) % 2) for r in rows])
        R2 = np.array([r["R2"] for r in rows])
        assert (r2 == R2).all() and all(r["R2"] == r["R2t"] for r in rows)
        print(f"  R_2(g°) = λ_D · x(g°), D = −q mod 8, λ_1, λ_3, λ_5, λ_7 = {lam[1]}, {lam[3]}, {lam[5]}, {lam[7]} "
              f"(x the bits at the place over 2): failures 0 of {N} q")
        P2 = np.array([r["P2"] for r in rows])
        q3 = np.array([r["q3"] for r in rows])
        kap = np.array([r["kappa"] for r in rows])
        G = (P2 + q3 + r2 + tsum) % 2
        assert ((G + n1) % 2 == kap).all()
        print(f"  κ = G + N_3@1(g°), G = P_2 + [q ≡ 3 mod 4] + R_2(g°) + Σ_v φ_v(g°) from the tables: failures 0 of "
              f"{N} q; "
              f"shares of 1: G {100 * G.mean():.2f}%, N_3@1 {100 * n1.mean():.2f}%, κ {100 * kap.mean():.2f}%")
        rng = np.random.default_rng(5)
        ctl = {"drop the term at ∞ (mixed-sign generators)": sum(v["N2"] != (v["direct"] ^ v["real"]) for v in anyv),
               "N g in place of −ξ_E N g": int((np.array([sum(r["phi0"]) % 2 for r in rows]) != n2).sum()),
               "shuffled N_3@2": int((rng.permutation(n2) != tsum).sum()),
               "G without R_2": int(((G + r2 + n1) % 2 != kap).sum()),
               "G without P_2": int(((G + P2 + n1) % 2 != kap).sum()),
               "G without Σφ": int(((G + tsum + n1) % 2 != kap).sum())}
        for i, t in enumerate(c["tabs"]):
            key = f"drop the term at the place over {int(t['pr'][0])} (#{i})"
            ctl[key] = int(((dsum + phis[:, i]) % 2 != n2).sum())
        print("  controls, failures: " + ", ".join(f"{k_} {v}" for k_, v in ctl.items()))
        assert all(v > 0.1 * N for k_, v in ctl.items() if "mixed" not in k_ and "∞" not in k_)
        assert ctl["drop the term at ∞ (mixed-sign generators)"] > 0
        print(f"  d = {d}: {time.time() - t0:.0f} s", flush=True)


def load_spin(d, files):
    rows = []
    for f in files:
        with open(f.replace("{d}", str(d))) as fh:
            rows += json.load(fh)
    rows.sort(key=lambda r: r["q"])
    return rows


def varying(M):
    """the columns of M that are not constant"""
    return M[:, M.min(axis=0) != M.max(axis=0)] if M.shape[1] else M


def f2_fit(cols, y, sample, rng):
    """does an F_2-linear combination of the columns equal y at every row? (solved on `sample` rows, checked on all)"""
    A = np.concatenate(cols, axis=1).astype(np.uint8)
    x = f2_solve(A[sample], y[sample].astype(np.uint8))
    return None if x is None else float((((A @ x) % 2) == y).mean())


def link_block(rows, d, alt, rng):
    """the symbol N_3@1(g°) against the local bits of g° at 2, d and ∞, the ray class bits of modulus 2^k d∞ (k = 1..4)
    and the governed bits of the previous task: χ² and parity scans, exact F_2 fits, and the controls"""
    pick = (lambda r: r["alt1"]) if alt else (lambda r: r)
    N = len(rows)
    chi = [np.array([pick(r)["chi"][i] for r in rows], dtype=np.int64) for i in range(len(rows[0]["chi"]))]
    x2, xd = varying(chi[0]), varying(np.concatenate(chi[1:], axis=1))
    ray = [varying(np.array([pick(r)["ray"][k] for r in rows], dtype=np.int64)) for k in range(4)]
    gv = np.array([r["gov"] for r in rows], dtype=np.int64)
    nf = (gv.shape[1] - 21) // 4
    pj, q64, lb_, fb_ = gv[:, :5], gv[:, 5:11], gv[:, 11:21], gv[:, 21:]
    N1, N2 = (np.array([pick(r)["N"][j] for r in rows], dtype=np.int64) for j in (1, 2))
    kap = np.array([r["kappa"] for r in rows], dtype=np.int64)
    G = (kap + N1) % 2
    print(f"  {'second choice of g°' if alt else 'g° of Theorem 5'}: {N} eligible q; shares of 1: N_3@1 "
          f"{100 * N1.mean():.2f}%, N_3@2 {100 * N2.mean():.2f}%; bits: g° at 2: {x2.shape[1]}, at d: {xd.shape[1]}, "
          f"ray class k = 1..4: {[m.shape[1] for m in ray]}; the symbols of F(S_0, 2): {4 * nf}")
    groups = {"g° at 2": x2, "g° at d": xd, "g° at 2 and d": np.concatenate([x2, xd], 1)}
    groups.update({f"ray class bits, 2^{k + 1} d∞": ray[k] for k in range(4)})
    groups.update({"P_2..P_6": pj, "q mod 64": q64[:, 1:], "L(S_0,2) at q_1, q_2": lb_,
                   "F(S_0,2) at the four primes": fb_})
    targets = {"N_3@1": N1, "N_3@2 (control)": N2, "κ + N_3@1 = G (control)": G}
    shuf = [rng.permutation(N1) for _ in range(20)]
    print("  χ² of one common share over the classes of a group (z of Wilson–Hilferty; groups of at most 12 bits), "
          "largest parity |z| of at most 3 bits, with the same for a shuffle of the target")
    for gname, M in groups.items():
        for tname, y in targets.items():
            if M.shape[1] <= 12:
                g = group_stats(classes_of(M, range(M.shape[1])), y, shuf)
                head = f"χ² z {g['z']:+6.1f} (m = {g['m']}, df {g['df']}), purity z {g['zp']:+6.1f}"
            else:
                head = "χ² not used (more than 12 bits)"
            top, _ = subset_scan(M, y, 3)
            nul = subset_scan(M, rng.permutation(y), 3)[0][0][0]
            print(f"    {gname:28s} {tname:26s} {head}; parity |z| {top[0][0]:6.2f} (shuffle {nul:.2f})")
    pool = np.concatenate([x2, xd, pj, q64[:, 1:3], lb_[:, :4]], 1)
    print(f"  any function of at most 3 of the {pool.shape[1]} bits (g° at 2 and d, P_2..P_6, bits 1, 2 of q, the "
          f"symbols of 4 elements of L(S_0,2) at q_1, q_2): the largest χ² (df 7) of the target against the joint "
          f"value, "
          f"and for a shuffle")
    for tname, y in targets.items():
        top, _ = subset_scan(pool, y, 3, True)
        nul = subset_scan(pool, rng.permutation(y), 3, True)[0][0][0]
        print(f"    {tname:26s} χ² {top[0][0]:9.1f}, shuffle {nul:.1f}")
    sample = rng.permutation(N)[:4000]
    one = np.ones((N, 1), dtype=np.int64)
    q8 = np.stack([(gv[:, 5] + 2 * gv[:, 6] + 4 * gv[:, 7]) == r for r in (1, 3, 5, 7)], 1).astype(np.int64)
    base = np.concatenate([x2, xd, q8, pj[:, :1]], 1)
    prods = np.stack([base[:, i] * base[:, j] for i in range(base.shape[1]) for j in range(i + 1, base.shape[1])], 1)
    fits = {"affine in the bits of g° at 2, d": [one, x2, xd],
            "affine in those and the bits of q mod 64, P_2..P_6": [one, x2, xd, q64[:, 1:], pj]}
    fits.update({f"affine in the ray class bits, 2^{k + 1} d∞": [one, ray[k]] for k in range(4)})
    fits["affine in all governed bits (P_j, q mod 64, L, F)"] = [one, pj, q64[:, 1:], lb_, fb_]
    fits["quadratic in the bits of g° at 2, d, q mod 8 (one-hot), P_2"] = [one, base, prods]
    print(f"  exact F_2 fits on 4,000 random rows, checked at all {N} (the share of rows fitted, - if no solution); "
          f"the "
          f"columns of the quadratic family: {1 + base.shape[1] + prods.shape[1]}")
    for fname, cols in fits.items():
        ncol = sum(m.shape[1] for m in cols)
        res = [f2_fit(cols, y, sample, rng) for y in (N1, N2, G, rng.permutation(N1))]
        print(f"    {fname:62s} ({ncol} columns): N_3@1 {'-' if res[0] is None else f'{res[0]:.4f}'}, N_3@2 "
              f"{'-' if res[1] is None else f'{res[1]:.4f}'}, G {'-' if res[2] is None else f'{res[2]:.4f}'}, shuffled "
              f"N_3@1 {'-' if res[3] is None else f'{res[3]:.4f}'}")
        if "quadratic" in fname:
            assert res[1] == 1.0 and res[2] == 1.0 and res[3] is None, res


def pair_chi(N1, N2, rng):
    N = len(N1)
    cell = [[int(((N1 == i) & (N2 == j)).sum()) for j in (0, 1)] for i in (0, 1)]
    ex = [[(cell[i][0] + cell[i][1]) * (cell[0][j] + cell[1][j]) / N for j in (0, 1)] for i in (0, 1)]
    chi = sum((cell[i][j] - ex[i][j]) ** 2 / ex[i][j] for i in (0, 1) for j in (0, 1))
    n2 = rng.permutation(N2)
    cs = [[int(((N1 == i) & (n2 == j)).sum()) for j in (0, 1)] for i in (0, 1)]
    es = [[(cs[i][0] + cs[i][1]) * (cs[0][j] + cs[1][j]) / N for j in (0, 1)] for i in (0, 1)]
    return cell, chi, sum((cs[i][j] - es[i][j]) ** 2 / es[i][j] for i in (0, 1) for j in (0, 1))


def link_part(a):
    rng = np.random.default_rng(29)
    for d in a.d:
        t0 = time.time()
        rows = load_spin(d, a.dumps)
        print(f"d = {d}: {len(rows)} eligible q in [{rows[0]['q']}, {rows[-1]['q']}] from {len(a.dumps)} dump(s)")
        for alt in (False, True):
            link_block(rows, d, alt, rng)
        print(f"  d = {d}: {time.time() - t0:.0f} s", flush=True)


def pair_part(a):
    """the independence of (N_3@1, N_3@2) over ranges of q, for both choices of the generator"""
    rng = np.random.default_rng(31)
    for d in a.d:
        rows = load_spin(d, a.dumps)
        print(f"d = {d}: {len(rows)} eligible q in [{rows[0]['q']}, {rows[-1]['q']}]")
        edges = [0, 500000, 1000000] + list(range(1500000, rows[-1]["q"] + 500000, 500000))
        for alt in (False, True):
            pick = (lambda r: r["alt1"]) if alt else (lambda r: r)
            tot = []
            for lo, hi in zip(edges, edges[1:]):
                sub = [r for r in rows if lo < r["q"] <= hi]
                if not sub:
                    continue
                N1 = np.array([pick(r)["N"][1] for r in sub])
                N2 = np.array([pick(r)["N"][2] for r in sub])
                cell, chi, chis = pair_chi(N1, N2, rng)
                tot.append((lo, hi, len(sub), cell, chi, chis))
            for lo, hi, n, cell, chi, chis in tot:
                print(f"  {'second' if alt else 'first '} choice, q in ({lo}, {hi}]: {n} q, counts {cell}, "
                      f"χ² {chi:.2f} "
                      f"(shuffled N_3@2: {chis:.2f})")
            for name, lo, hi in (("q ≤ 10^6", 0, 10 ** 6), ("q > 10^6", 10 ** 6, 10 ** 9), ("all", 0, 10 ** 9)):
                sub = [r for r in rows if lo < r["q"] <= hi]
                if sub:
                    N1 = np.array([pick(r)["N"][1] for r in sub])
                    N2 = np.array([pick(r)["N"][2] for r in sub])
                    cell, chi, chis = pair_chi(N1, N2, rng)
                    print(f"  {'second' if alt else 'first '} choice, {name}: {len(sub)} q, counts {cell}, "
                          f"χ² {chi:.2f} "
                          f"(df 1, p = {math.erfc(math.sqrt(chi / 2)):.4f}; shuffled {chis:.2f})")


def bias_part(a):
    """κ against the parity of the bits 1, 2 of q mod 8 at d, from the lean scan of inert_kappa.py (dump a.dumps[0])"""
    rng = np.random.default_rng(37)
    for d in a.d:
        rows = np.array([[int(v) for v in line.split()[:3]] for line in open(a.dumps[0])
                         if line.split()[0] == str(d)])
        q, kap = rows[:, 1], rows[:, 2]
        print(f"d = {d}: {len(q)} eligible q in [{q.min()}, {q.max()}] from the scan of inert_kappa.py")
        ranges = [("q ≤ 5·10^5", 0, 500000), ("5·10^5 < q ≤ 3·10^6", 500000, 3 * 10 ** 6), ("all", 0, 3 * 10 ** 6)]
        for name, lo, hi in ranges:
            m = (q > lo) & (q <= hi)
            qq, kk = q[m], kap[m]
            par = ((qq >> 1) & 1) ^ ((qq >> 2) & 1)
            n = len(qq)
            z = (n - 2 * int((par != kk).sum())) / math.sqrt(n)
            cls = ", ".join(f"q ≡ {r}: {100 * kk[qq % 8 == r].mean():.2f}% of {int((qq % 8 == r).sum())}"
                            for r in (1, 3, 5, 7))
            bits = np.stack([(qq >> b) & 1 for b in range(1, 6)], 1).astype(np.uint8)
            top, ns = subset_scan(bits, kk, 3)
            nul = max(subset_scan(bits, rng.permutation(kk), 3)[0][0][0] for _ in range(20))
            print(f"  {name}: {n} q; κ = 1 at {100 * kk.mean():.2f}%; parity of bits 1, 2 of q (the symbol (2/q) = -1 "
                  f"for q ≡ 3, 5 mod 8) against κ: signed z {z:+.2f} (z > 0: κ = the parity more often); by q mod 8: "
                  f"{cls}; "
                  f"the largest |z| over the {ns} sets of at most 3 of the bits 1..5 of q: {top[0][0]:.2f} at "
                  f"{[f'b{j + 1}' for j in top[0][1]]} (largest of 20 shuffles: {nul:.2f})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", required=True,
                    choices=("scan", "test", "oor", "defect", "normal", "share", "spin", "link", "pair", "bias"))
    ap.add_argument("--d", type=int, nargs="*", default=[11])
    ap.add_argument("--qlo", type=int, default=1)
    ap.add_argument("--qhi", type=int, default=100000)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--chunk", type=int, default=40)
    ap.add_argument("--dump", default="")
    ap.add_argument("--share", action="store_true")
    ap.add_argument("--dumps", nargs="*", default=[])
    ap.add_argument("--sections", default="groups,scans,fits")
    a = ap.parse_args()
    if a.part == "scan":
        scan(a)
    elif a.part == "oor":
        oor(a)
    elif a.part == "defect":
        defect(a)
    elif a.part == "normal":
        normal(a)
    elif a.part == "share":
        share_part(a)
    elif a.part == "spin":
        spin(a)
    elif a.part == "link":
        link_part(a)
    elif a.part == "pair":
        pair_part(a)
    elif a.part == "bias":
        bias_part(a)
    else:
        test(a)


if __name__ == "__main__":
    main()
