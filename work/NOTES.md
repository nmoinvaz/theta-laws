# NOTES: review of proofs/inert-255.md (law 255)

## 16:48-17:10 UTC  Reading pass 1 (by hand; verdicts provisional)

Re-derived each claim. Conventions: dc(s,t)=s c(t)-c(st)+c(s) (mod 2 signs vanish); cup (a∪b)(s,t)=a(s) s b(t).

Step 1  follows. H^1(Q_p,V)=0 (norm Q_{p^3}^x/sq -> Q_p^x/sq is iso: val 3 odd, norm F_{p^3}^x->F_p^x onto, odd degree).
  V (+) F_2 = F_2^3 = Ind, so H^1(Q,V)=ker N on L^x/sq. OK. L=P^3 (tame, e=3) at 2, d=P^2 Q: 3 primes, matches rank 5 = 1 unit+1 tors+3 S-units.
  Local image dims 1 at 2 and at d: |E(Q_v)/2| = |E(Q_v)[2]| |2|_v^-1. OK. E(R) connected (one real root). OK.
  Gap-a (latent bug, not triggered): selmer_step `want = len(polrootspadic)+[v==2]`; dim E(Q_v)[2] is 0,1,2 for 0,1,3 roots, so 3 roots would give 3 not 2.
  Gap-b (not a soundness issue): basis of F(S,2) in inert_cassels.selmer_fields adds Cl[2] gens g^(c) with (x)=g^c, but F(S,2) needs Cl_S[2];
        they differ when S-primes span a proper nonzero subgroup of Cl (d=163, Cl=Z/4). Only affects *finding* alpha, which is checked directly after.
  Ш^1_S(Z/2)=0 also for S'=S+{p}: a char involving p is ramified at p so not locally trivial there. OK. Ш^2 via Poitou-Tate (NSW 9.2.3) OK.
  Not stated: Ш^2_{S'}(V)=0 needs the extra primes p to have H^2(Q_p,V)=0 (true: dual to V^{G_p}=0, Frob 3-cycle). Fine.
Step 2  follows (PS alternating for elliptic curves, polarization from rational point). Citation has no theorem number: UNVERIFIED (Annals, not on arXiv).
Step 3  cochain algebra rechecked: sigma._D x = sigma x + psi(sigma) 2 sigma x since -x = x+2x on E[4]. dc = psi ∪ xi_1 follows (2rho=xi_1 exactly, choose rho_0 so).
  dM = psi∪db + dc∪xi_2 = psi∪(xi1∪xi2) + (psi∪xi1)∪xi2 = 0. OK. Reciprocity for M on G_S'. OK. Local terms at S: v=inf gives 0 since H^1(R,V)=0.
  tau_v unramified outside S' (iota injective on H^1(I,E[2])). OK.
Step 4  rechecked: c' = c + psi * sigma e_1 is a cocycle on G_p (verified by expansion), dh = xi_1∪xi_2 on G_p, h(phi^3)=0. inv(psi∪beta)=beta(Frob) for psi ramified, beta unram (Hilbert symbol). OK.
Step 5  rechecked: db_L = y_2∪y_1 (4 cases), d(y1y2)=y1∪y2+y2∪y1 so db'_L=y1∪y2. Transfer commutes with d. y_k(h_i(g)) = xi_k(g)_{g(i)}. Cor identity OK.
  Surjectivity onto Gamma_0: V absolutely irreducible over F_2, H^1(S_3,V)=0 (V free over Sylow Z/2). OK.
  Needs N_{F/L}(alpha)=xi_2 only mod squares of L (z^2=N(alpha) works). Fine.
  Two primes over p alike: (alpha/P)(alpha/P')=(N alpha/p)=1 since xi_2 trivial locally. OK.
Step 6  rests on the script (checked below).
Step 7  assembly OK. Needs s semantics (to read in PARI doc).
Corollary: Ш[2]∩2Ш=0 => Ш[2^inf]=Ш[2] needs also Ш_div[2]=0 (true: Ш_div[2] ⊂ kernel of pairing). BT Thm 1.1 hypotheses: to read.
  Uses Rubin (L!=0 => Ш finite) implicitly in the odd case, not cited.

## 17:05 UTC  Numerics so far
- BT arXiv 2506.03465v2 read (extracted text in ~/dl/bt_txt): Thm 1.1 = E/K CM, any prime p, corank Sel_{p^inf}(E/K)=0 => ord L(E/K,s)=0; "in particular if E descends to Q, (1.1) holds" (the Q statement). Matches the corollary's use. The text has NO "Annals" mention (arXiv v2, Oct 2025): "to appear in the Annals" is unsupported by what I read.
- PARI doc (online, pari.math.u-bordeaux.fr/dochtml, ellrank): s = "(even) rank of Ш[2]/2Ш[4]", "computes unconditionally" C (Selmer rank), T, s; r2=C-T-s. So t=[s=2] correct reading when C=2.
- t_step7.py: ellrank at the 8 base cases at effort 0,3,8: all identical to the proof's table.
- t_step6.py (own code, only P_d from docs): d=43: F=L(sqrt xi_1) (xi_1=class of 1st point on E^(-11)) is a sextic subfield of Q[x]/P_43, the other two Selmer classes are not.
  Over F, P_43 = 2+2+8, alpha = disc of a quadratic factor: (alpha) square ideal, rel. disc of F(sqrt alpha)/F has norm 2^4, alpha<0 at both real places,
  N_{F/L}(alpha) is Selmer class #1 != xi_1 (#0). 1000 cell primes (to 27733): P_d pattern == F(sqrt alpha) pattern at all 1000 (501 [6,6], 499 [3,3,3,3]).

## 17:00 UTC (real clock 16:58-17:03; earlier header "17:05" was a typo)  more numerics
- t_step6.py at d=163: F=L(sqrt sel[1]) (xi_1 = class of the 1 point of E^(-43)) is a subfield of Q[x]/P_163; the other two are not.
  P_163 over F = 2+2+8; (alpha) square ideal; rel. disc of F(sqrt alpha)/F norm 2^10 (=1024 as stated); alpha>0 at both real places;
  N(alpha) is Selmer class #0 != xi_1 (#1); 1000 cell primes (to 27109): P_d pattern == F(sqrt alpha) pattern at all 1000 (507 [6,6], 493 [3^4]).
  Note P_d over F has TWO quadratic factors (alpha and its conjugate over L): consistent, Gal(F/L) acts.
- t_cor.py (PARI lfun on twist, Om = E.omega()[0]; R = sqrt(dm) L/Om is an integer to 1e-35): d=43, 200 twists with I+s=0 and even count: v2(R)=3 at 200/200.
  200 with odd count: R=0 at 51, v2=5 at 95, 7 at 46, 9 at 8; none below 5. (cor43_0.txt cor43_1.txt, sumcor.py)
- Lean not installed here (no lean/lake): Inert255.lean NOT re-run. It takes Twist255 (Steps 3-6), Classes255, Base43/163 as hypotheses; it proves only
  group identity cup=cor on Gamma_0 and class-at-2 arithmetic. So Lean does not check Steps 3,4,6 at all.

## 17:10 UTC  mutations (copies in work/mut/m*, run with --X 20000 --workers 1; baseline m0 at X=200000 passes: 6655 / 4933 twists)
- m1 chi sign flipped (43: -2, 163: +2): alpha_step still finds alpha with conductor 2^4, (alpha) square, N(alpha) another Selmer class; ONLY the `same` check
  (Q[y]/P_43 ≅ F(sqrt alpha)) fails -> AssertionError in alpha_step. So the sign of chi is detected only through the identification with the stored P_d, not through any property the proof uses.
  Reason: beta is solved against rhs containing (chi/p), so alpha=chi*beta has the same symbols whatever chi is; alpha differs only by an element of the kernel of the symbol map.
- m2 other Selmer class as xi_1 (d=43, point list reversed): alpha_step: F(sqrt alpha)/F ramified at 43 (conductor norm 29584), (alpha) has odd valuation at 43; same=False -> AssertionError.

## 17:16 UTC  mutations done, corollary done, stretch started
- m3a (drop base case 4n=5 mod 8): runs to exit 0, NO assert fires. The script never asserts that all four classes have a base case; only the 81k-twist check (which does not need the base) still passes. (finding: base-case coverage not asserted)
- m3b (t flipped at the m=3 mod 8 base): AssertionError in the base loop ("s = 2 exactly where count even: False"). Caught.
- m4 (P_d constant term 262 -> 263): crash TypeError 'NoneType' not iterable in alpha_step (f2_solve returns None, no assert). Caught, but by a crash.
- Summary: m1 and m2 are caught only by the `same` assert; m3a is not caught; m3b and m4 caught.
- Corollary at d=163, 200 even + 200 odd (m<25000 random sample of the cell): even: v2=3 at 200/200; odd: R=0 at 16, v2=5 at 99, 7 at 52, 9 at 30, 11 at 3; none in 1..4. All |R - round(R)| < 5e-35.
- Stretch scan (explore.py, m<4000, all five d): (C=r2+s, s) by (class at 2, I, s). Families with I=1,s=0 and one special prime q, C constant 2, s varies:
  d=11: q=13,19,29,41,61,73 (C=0 at q=7,17); d=19: q=13,53,...; d=43: q=19,37,71,...; d=67: q=11,41,..; d=163: q=5 (all 4 classes), 11. C=0 at q=3,5,7 (d=43), q=3,5,7 (d=67), q=3,7 (d=163).
  fam.py d q X collects m=q*n, 4*q*n with n in cell (I=s=0).

## 17:25 UTC  Stretch results so far (all PARI, own code: fam.py, an2.py, fit_sel.py, fit_sel2.py, fit.py, check_beta.py, test_P.py)
Family: m = q n or 4 q n, -m fundamental, n squarefree product of primes p with (-d/p)=1 and a_p odd (cell of (255)), q fixed prime inert in K (I=1, s=0).
Twists scanned (m<=60000, 100000 at d=43): d=11 q=13: 257 twists, d=19 q=13: 241, d=43 q=19: 223, d=163 q=5: 348. In all of them 2-Selmer rank C = r2+s = 2 and ellrank s in {0,2}, about half each.
  an2.py: model [s=2] = kappa + sum_{p|n} f(p) (mod 2) with ONE constant kappa and f(p) free: consistent at all four families (97-112 spare equations at d=11,19,43; 35 at d=163).
  d=163,q=5: own local-image code: Sel_2 = the same 2-dim subgroup of L^x/sq in all 8 classes (class at 2 x (-n/5)).
  fit.py: with F=L(sqrt xi_1), xi_1 = Selmer class #0, beta in F(S,2) with square norm, S={2,5,163}: fit [s=2] = kappa + symbol(beta at P_p) on 311 prime n=p: solvable (symbol rank 6 of 9 products), predicts all 36 composites.
  check_beta.py: N_{F/L}(beta) = Selmer class #1 != xi_1; F(sqrt beta)/F ramified only at 2 and 163 (rel disc norm 2^10 163^2), unramified at 5.
  test_P.py with the degree-12 polynomial of F(sqrt beta) (polredabs): P_{163,5} = x^12 - 2x^11 - 24x^10 - 2x^9 - 11x^8 + 44x^7 + 2240x^6 - 2668x^5 - 5527x^4 + 5906x^3 + 1586x^2 - 274x + 81:
  [s=2] == #{p | n : P mod p = two sextics} (mod 2) at 348/348 twists, all 4 classes at 2 (kappa = 0 here).

## 17:40 UTC  Step 1 independent, stretch at all five d, controls
- step1_indep.py (own sampler of local images, own L(S,2)): d=43: 24 twists (6 per class at 2, incl. composite m up to 2971): 3 of 3 nonzero classes are Selmer at every one; ellrank C=r2+s=2 at all 24. d=163 same (24 twists, 3 of 3). 
- explore.py tables (I=s=0 rows) agree: C=2 in all four classes at 43 (192 twists to 4000) and 163.
- Stretch families (m = q n or 4 q n, n in cell I=s=0, q fixed prime inert in K), Sel_2 rank 2 constant (own local images at 2,d,q: same subgroup of L^x/sq in all 8 classes (class at 2 x (-n/q))), s in {0,2}:
    d=11 q=13: 257 twists | d=19 q=13: 241 | d=43 q=19: 223 | d=67 q=11: 209 | d=163 q=5: 1582 (to m<=3e5)
  fit F=L(sqrt xi_1), beta in F(S,2), S={2,d,q}: solvable at all five, symbol rank 5-6, 135-157 prime fits, 51-121 composites held out all right.
  Degree-12 field F(sqrt beta) (polredabs) gives P_{d,q}; [s=2] == kappa + #{p|n: P mod p two sextics} mod 2 on ALL twists, all 4 classes at 2:
    d=163 q=5 kappa=0 (1582/1582, 1234 held out of the fit range m>60000); d=11 q=13, d=19 q=13, d=43 q=19, d=67 q=11: kappa=1.
  Control: random y in an2-style system: 51-63 inconsistent equations, so the test has power.
- Next: write ~/out7/REPORT.md.

## 17:45 UTC  REPORT.md written (~/out7/REPORT.md). Done.
