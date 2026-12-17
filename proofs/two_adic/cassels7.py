"""(67): the Cassels pairing on Sel₂ of the twist at d = 7 over one prime with λ ≡ 1 mod 4.

K = Q(√−7), z = z₇, s = √−7 = 2z − 1, e₂ = −s z⁴, e₃ = s z̄⁴, E_λ: y² = x(x − λe₂)(x − λe₃), and M = K(σ), σ² = s,
which is Q((−7)^(1/4)). Let Λ = (λ, λ, 1) and Λ' = (λ, 1, λ) in (K*/K*²)³, by x − λe_i = d_i z_i². With β = β₀ + β₁σ
a generator of a prime of M over (λ), N(β) = λ, Cassels's pairing is A_z₇ A_z̄₇ (β'γ/𝔓) with the conic points
Q₁ = (β₀, λ, β₁) on λz₂² − z₃² = λs t² and Q₃ = (2z, −z³, 1) on z₁² − z₂² = e₂ t², γ = 4z̄ + z³ + σz⁴, and

    A_v = (L₁L₃(P_v), λ)_v,  L₁ = β₀z₂ − z₃ − sβ₁t,  L₃ = 2z z₁ + z³ z₂ − e₂ t,  P_v ∈ D_Λ(K_v).

Reciprocity in K and M turns the law into the 2-adic identity (★) A_v = c R_v at v = z₇, z̄₇, with one sign c and

    R_v = (2z, λ)_v (β₀, −sλ)_v (γσ, β)_w,  w the place of M over v.

Part 1 checks (★) at every class of β mod 2^n in O_w*, n ≤ NMAX, with λ ≡ 1 mod 4, by 2-adic arithmetic with
tracked precision. A class is split until every square class used is fixed by it, and each A_v is taken at a point
of D_Λ(Q₂) found for the whole class. Where β₀ ≡ 0 mod 4 at z₇, (β₀, −sλ) = 1, as −sλ/(sβ₁)² ≡ 1 mod 16. It also
finds a point of D_Λ' at every class of λ ≡ 1 mod 4, so Λ and Λ' are in Sel₂ at both places over 2.

Part 2 computes the pairing directly at the primes λ ≡ 1 mod 4 below --max, both conjugates, with β from bnfisprincipal
in M, and compares it with (s/𝔭)₄ (z/𝔭) of (67). Controls: z̄ for z, and (s/𝔭)₄ alone. bnfcertify proves that M has
class number 1.

usage: uv run -q --with cypari2 python proofs/two_adic/cassels7.py [--max 100000]
"""

import argparse

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)

GP = r"""
NP = 60;
rp(a) = padicprec(a, 2) - valuation(a, 2);
M = bnfinit(x^4 + 7, 1);
zM = (x^2 + 1)/2;
gs = Mod((4*(1 - zM) + zM^3 + x*zM^4) * x, x^4 + 7);
W2 = idealprimedec(M, 2);
wz = if (nfeltval(M, zM, W2[1]) > 0, W2[1], W2[2]);
wb = if (nfeltval(M, zM, W2[1]) > 0, W2[2], W2[1]);
R2 = polrootspadic(y^2 - y + 2, 2, NP);
rz = if (valuation(R2[1], 2) > 0, R2[1], R2[2]);
rb = 1 - rz;
\\ square class fixed: 1 square, 0 not, -1 unknown
sq(a) = if (a == 0 || rp(a) < 3, -1, if (valuation(a, 2) % 2 == 0 && (a / 2^valuation(a, 2) - 1) % 8 == 0, 1, 0));
hil(a, b) = if (a == 0 || b == 0 || rp(a) < 3 || rp(b) < 3, 0, hilbert(a, b, 2));
XS = concat(vector(13, t, vector(33, r, (r - 17) * 2^(t - 5))));
\\ A_v at the place with root r for b0, b1 of the class; 0 if no point fixes it
Av(r, b0, b1) = {
  my(s = 2*r - 1, e2 = -10 - r, e3 = -11 + r, lam = b0^2 - s*b1^2, q1, q2, q3, L1, L3, h);
  for (i = 1, #XS,
    my(xv = XS[i] + O(2^NP));
    if (XS[i] == 0, next);
    q1 = xv / lam; q2 = (xv - lam*e2) / lam; q3 = xv - lam*e3;
    if (sq(q1) != 1 || sq(q2) != 1 || sq(q3) != 1, next);
    q1 = sqrt(q1); q2 = sqrt(q2); q3 = sqrt(q3);
    L1 = b0*q2 - q3 - s*b1; L3 = 2*r*q1 + r^3*q2 - e2;
    h = hil(L1 * L3, lam);
    if (h != 0, return(h)));
  0
};
\\ R_v without the M-symbol
Rv(r, b0, b1, pl) = {
  my(s = 2*r - 1, lam = b0^2 - s*b1^2, h1, h2);
  h1 = hil(2*r, lam);
  h2 = if (pl == 0 && valuation(b0, 2) >= 2, 1, hil(b0, -s*lam));
  h1 * h2
};
\\ a point of D_Λ' for lam, Λ' = (lam, 1, lam)
pt2(r, lam) = {
  my(e2 = -10 - r, e3 = -11 + r);
  for (i = 1, #XS,
    my(xv = XS[i] + O(2^NP));
    if (XS[i] == 0, next);
    if (sq(xv/lam) == 1 && sq(xv - lam*e2) == 1 && sq((xv - lam*e3)/lam) == 1, return(1)));
  0
};
"""

GP2 = r"""
K = bnfinit(y^2 - y + 2, 1);
s7 = Mod(2*y - 1, K.pol);
zz = Mod(y, K.pol);
toM(a) = subst(lift(a), y, (x^2 + 1)/2);
emb(a, rt) = subst(lift(a), y, rt);
ct(lam, p) = {
  my(B, b, b0, b1, rts, res = 1, lm, rt, xs, z1, z2, z3, L1, L3, found, sg);
  B = idealfactor(M, toM(lam)); b = lift(nfbasistoalg(M, bnfisprincipal(M, B[1, 1])[2]));
  b0 = polcoeff(b, 0) + polcoeff(b, 2) * s7; b1 = polcoeff(b, 1) + polcoeff(b, 3) * s7;
  if (b0^2 - s7 * b1^2 != lam, return(0));
  rts = polrootspadic(y^2 - y + 2, 2, NP);
  for (k = 1, 2,
    rt = rts[k]; lm = emb(lam, rt); found = 0;
    for (t = -6, 6, for (r = -400, 400, if (found || r == 0, next);
      xs = r * 2^t + O(2^NP);
      z1 = xs / lm; z2 = (xs - lm * emb(-10 - zz, rt)) / lm; z3 = xs - lm * emb(-11 + zz, rt);
      if (sq(z1) != 1 || sq(z2) != 1 || sq(z3) != 1, next);
      z1 = sqrt(z1); z2 = sqrt(z2); z3 = sqrt(z3);
      L1 = emb(b0, rt) * z2 - z3 - emb(s7 * b1, rt); L3 = 2 * rt * z1 + rt^3 * z2 - emb(-10 - zz, rt);
      if (hil(L1 * L3, lm) == 0, next);
      res *= hil(L1 * L3, lm); found = 1));
    if (!found, return(0)));
  rts = polrootspadic(y^2 - y + 2, p, NP);
  for (k = 1, 2, rt = rts[k]; if (valuation(emb(lam, rt), p) == 1, break));
  sg = sqrt(emb(s7, rt));
  L1 = emb(b0, rt) * sg - emb(s7 * b1, rt);
  L3 = 2 * rt * emb(1 - zz, rt)^2 * sg + rt^3 * sg - emb(-10 - zz, rt);
  res * hilbert(L1 * L3, emb(lam, rt), p)
};
syms(lam, p) = {
  my(rts = polrootspadic(y^2 - y + 2, p, 5), rt);
  for (k = 1, 2, rt = rts[k]; if (valuation(emb(lam, rt), p) == 1, break));
  rt = lift(truncate(rt)) % p;
  [if (Mod(2*rt - 1, p)^((p - 1)/4) == 1, 1, -1), kronecker(rt, p), kronecker(1 - rt, p)]
};
lamof(P) = {
  my(l = nfbasistoalg(K, bnfisprincipal(K, P)[2]), P7 = idealprimedec(K, 7)[1]);
  if (nfhilbert(K, l, s7, P7) == -1, l = -l); l
};
good(l) = {my(P2 = idealprimedec(K, 2)); nfeltval(K, l - 1, P2[1]) >= 2 && nfeltval(K, l - 1, P2[2]) >= 2};
run2(top) = {
  my(n = 0, neg = 0, bad = 0, cz = 0, c4 = 0, l, c, w);
  forprime (p = 3, top,
    if (p % 4 != 1 || kronecker(-7, p) != 1, next);
    foreach (idealprimedec(K, p), P,
      l = lamof(P);
      if (!good(l), next);
      c = ct(l, p); w = syms(l, p);
      if (c == 0, error("no point"));
      n++; neg += (c == -1); bad += (c != w[1] * w[2]); cz += (c == w[1] * w[3]); c4 += (c == w[1])));
  [n, neg, bad, cz, c4]
};
"""


def load(text):
    """evaluate each top-level GP statement of text on its own, braces and comments dropped"""
    stmt = []
    for line in text.splitlines():
        line = line.split("\\\\")[0].rstrip()
        if not line.strip():
            continue
        stmt.append(line.strip().rstrip("{").rstrip() if line.rstrip().endswith("{") else line.strip())
        if not line.startswith(" ") and line.rstrip().endswith(";") or line.strip() == "};":
            body = " ".join(x for x in stmt if x != "};")
            pari(body)
            stmt = []


def part1(nmax):
    load(GP)
    out = {}
    for pl, (root, w) in enumerate((("rz", "wz"), ("rb", "wb"))):
        vals, nclass, depth, stack = set(), 0, 0, [(a, b, 3) for a in range(8) for b in range(8)]
        while stack:
            a, b, n = stack.pop()
            if pl == 0:
                b0, b1, glob = f"({a} + O(2^{n}))", f"({b} + O(2^{n}))", f"{a} + {b}*x"
            else:
                b0, b1, glob = f"(({2 * a + b} + O(2^{n + 1}))/2)", f"(({b} + O(2^{n}))/2)", f"{a} + {b}*(1 + x)/2"
            lam = pari(f"{b0}^2 - (2*{root} - 1)*{b1}^2")
            if int(pari(f"valuation({lam}, 2)")) > 0:
                continue                                                # β not a unit
            if int(pari(f"rp({lam})")) < 3:
                stack += [(a + i * 2**n, b + j * 2**n, n + 1) for i in (0, 1) for j in (0, 1)]
                continue
            if int(pari(f"lift(truncate({lam})) % 4")) != 1:
                continue
            A = int(pari(f"Av({root}, {b0}, {b1})"))
            R = int(pari(f"Rv({root}, {b0}, {b1}, {pl})"))
            if A == 0 or R == 0:
                assert n < nmax, (pl, a, b, n)
                stack += [(a + i * 2**n, b + j * 2**n, n + 1) for i in (0, 1) for j in (0, 1)]
                continue
            H = int(pari(f"nfhilbert(M, gs, {glob}, {w})"))
            vals.add(A * R * H)
            nclass += 1
            depth = max(depth, n)
        out[pl] = (vals, nclass, depth)
    pts = {}
    for pl, root in enumerate(("rz", "rb")):
        miss = [m for m in range(1, 2**8, 4) if int(pari(f"pt2({root}, {m} + O(2^8))")) == 0]
        pts[pl] = miss
    return out, pts


def part2(top):
    load(GP2)
    return [int(v) for v in pari(f"run2({top})")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100000)
    ap.add_argument("--nmax", type=int, default=14)
    args = ap.parse_args()
    out, pts = part1(args.nmax)
    h, cert = int(pari("M.no")), int(pari("bnfcertify(M)"))
    assert h == 1 and cert == 1
    print("M = Q((−7)^(1/4)): class number 1, certified by bnfcertify; N(γ) =", pari("factor(norm(gs / x))"))
    for pl, name in enumerate(("z₇", "z̄₇")):
        vals, nclass, depth = out[pl]
        print(f"(★) at {name}: A_v R_v over {nclass} classes of β, split to 2^{depth}: values {sorted(vals)}")
        print(f"D_Λ' has a point at every class of λ ≡ 1 mod 4 mod 2^8 at {name}: {not pts[pl]}")
    c = {v for pl in out for v in out[pl][0]}
    assert len(c) == 1 and not pts[0] and not pts[1]
    print(f"(★) holds with c = {c.pop()} at both places")
    n, neg, bad, cz, c4 = part2(args.max)
    print(f"direct pairing at the {n} primes 𝔭 = (λ), λ ≡ 1 mod 4, of norm below {args.max}: -1 at {neg}; "
          f"(s/𝔭)₄ (z/𝔭) differs at {bad}")
    print(f"controls: (s/𝔭)₄ (z̄/𝔭) matches at {cz} of {n}, (s/𝔭)₄ alone at {c4} of {n}")
    assert bad == 0


if __name__ == "__main__":
    main()
