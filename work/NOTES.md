# NOTES (task 22)

## 2026-12-23 04:3x UTC
- Read inert-255/256/259/262 proofs. Plan: H6 <=> xi cup xi' = 0 in H^2(G_{L,S}, Z/2) by the exact sequence
  H^1(F_xi,S) -cor-> H^1(L,S) -(cup xi)-> H^2(L,S) (index-2 subgroup, Z/2 coefficients). Poitou-Tate:
  Sha^2_S(L,mu2) = Sha^1_S(L,Z/2)^dual = Hom(Cl(L)...) = 0 since Cl(L)=1. So H6 <=> (xi,xi')_w = 1 at w | S.
  Places: w|inf (1 real), w|2 (1, totally ramified), w|q (deg 1 and 2; deg 1 unit-unit; deg 2 by sum rule),
  w|d (ramified w_a, unramified w_b; need v(a) even at w_b: finite check at the 5 d).
  So Cl_S(F_xi) should NOT matter. To be verified by data (existence of alpha with exact valuations).

## 2026-12-23 (later; see `date -u` in next entry)
- Infrastructure: laws/inert_261.py Engine (G_T from masks), inert_262.field/norm_solutions (F(S,2), norm map linear),
  inert_256_fit.f2_space/h1_classes. Plan: laws/inert_h6.py imports these, tests (i) Cl(L)=1, places of L over S,
  (ii) symbols nfhilbert at every w|S for all independent pairs in G_T, (iii) alpha by linear algebra + exact check,
  (iv) Cl_S(F)[2] record, (v) controls: non-Selmer pair, wrong place, dropped units, field with even class number.
- Next: quick experiment on one (d,q) in work/exp1.py.

## 2026-12-23 04:3x UTC  (exp1: d=11, T={13})
- KEY FINDING: not every ordered pair works. Pair (88,25)=(xi, xi*xi_E)... symbols at both places over d are -1, no alpha.
  Reason: Selmer class at d is 0 or lambda (line of the 2-torsion point); lambda has ODD valuation at w_b (the
  unramified degree-1 place over d), so (lambda,lambda)_{w_b} = (lambda,-1)_{w_b} = -1. So H6 for (xi,xi') holds iff
  NOT (nu(xi)=nu(xi')=1), nu = parity of valuation at w_b. In a plane nu has a kernel, so a basis (xi,xi') with alpha always
  exists (alternation: <xi,xi'> = <xi,xi xi'>). This matches 259: "2 only with xi_i xi_j".
- At 2, infinity, q: symbols trivial for all pairs (one place at 2, inf; at q deg-1 place unit-unit, deg-2 by sum rule).
- Cl_S(F) was trivial in this case; need data where Cl_S(F)[2] != 0.

## 2026-12-23 04:5x UTC
- Simplification: no isotropy needed. Selmer class at each v in S is in a group of order <= 2 ({0,lambda_v}); symbol
  (xi,xi')_w with both nonzero = (lambda,lambda)_w = (lambda,-1)_w. At w|q deg 1: unit-unit => 1; deg 2: -1 is a square in
  Q_{q^2} => 1. At 2 (one place) and d: compute (finite, 5 d). At d = -1 at both places (lambda odd valuation at w_b).
  At inf: image 0. So alpha exists iff NOT(nu(xi)=nu(xi')=1), nu = [xi nonzero at d] = parity of v_{w_b}.
- Theorem uses only: Cl(L)=1 (certified), Poitou-Tate Sha^2_S(mu2)=Sha^1_S(Z/2)^dual (MR Lemma 3.2 proof cites [Mi, I.4.10]), the cor/cup LES.
- bnfcertify on F (deg 6) at q=1987 takes > 60 s; at q=23 about 1 s. Use pari("(F)->alarm(T, bnfcertify(F))") and catch
  cysignals AlarmInterrupt. Plan: certify only with a budget; report counts.
- Engine init for pool of 162 inert q is fast (<1 s). en.sel(T, sgn(k)) gives G_T masks.
- Next: write laws/inert_h6.py (steps: base, exact, sweep256 q<=2000, sweep259/262 q<=60, controls), then proofs/inert-h6.md, results, REPORT.

## 2026-12-23 05:0x UTC
- laws/inert_h6.py written (steps base/exact/sweep/control). base+exact ran OK at all 5 d: (lambda,lambda)_{w_a}=(..)_{w_b}=-1,
  parity odd at both w_a and w_b (so "w_a for w_b" is NOT a discriminating control; use the place over q instead),
  (lambda,lambda) at 2 = 1 in the four classes. nu(xi_E) = 1 at d=11,19,67 and 0 at d=43,163.
- control found: Q(sqrt(-21)), S={2,inf}, Cl=(2,2): pairs with all symbols 1 and no alpha exist (24 of them) (work/exp5.py).
- Next: test sweep on small Q, then full runs in background with nice, logs in work/run_*.log.

## 2026-12-23 04:42 UTC (correction: the entry above stamped "05:0x" was a guess; actual time then ~04:35)
- sweep 256 at d=163 (81 sets, q<=2000, all asserts pass) takes 45 s without certification, 152 s with cert-q 800 / 20 s
  (99 of 108 attempts certified, 9 timed out). Criterion matches at all 486 ordered pairs. Needs Cl_S[2] element at 63 pairs.
- Running next: fams 255,259,262 at Q=60 all d, to time them. Then final runs into results/inert_h6.txt.
- TODO: proofs/inert-h6.md; REPORT.md at ~/out22; lint; controls step test.

## 2026-12-23 04:58 UTC
- run_sets (fams 255,259,262 at Q=60, 4 workers, cert 20 s on every field) started 04:41, still running at 04:58 (certification
  of r=4 fields probably slow). If not done by ~05:10, kill and set cert for sets to a smaller budget (cert-secs 5).
- Drafted work/inert-h6.draft.md (intro + statement). Proof outline: Step1 cor/cup LES; Step2 Sha^2=0 by Cl^+(L)=1 + PT;
  Step3 symbols of Selmer classes by place (inf: image 0; q: deg-1 units, deg-2 -1 square; 2: data; d: data -1,-1);
  Step4 planes have basis (kernel of nu). Consequence section: 256 (xi_E, kappa class with nu=0; nu(xi_E)=1 at d=11,19,67),
  259, 262: only data per set = base matrices + explicit alpha.

## 2026-12-23 05:00 UTC
- Sets sweep (255, 259, 262 at Q=60, cert 20 s) finished in 822 s on 4 workers: all assertions pass. Only r in {0,2} occur at q<=60
  (r=4 sets exist at q<=400, see results/inert_262.txt). Adding fams "259r4", "262r4": first --r4 sets with r=4 at q<=--Q4.
- Plan: separate runs each <20 min appended to results/inert_h6.txt: R1 base exact control; R2 256; R3 255 259 262; R4 259r4 262r4.

## 2026-12-23 04:56 UTC
- laws/inert_h6.py lint clean; docstring final. Launched work/run_all.sh (4 runs sequential, 4 workers each, nice 10): base/exact/control,
  256 (cert-q 500), 255/259/262 (cert 10 s), 259r4/262r4 (r4=2). Output -> work/final.log (ends with DONE). Expected ~35-40 min.
- While waiting: write proofs/inert-h6.md (draft in work/inert-h6.draft.md) and REPORT.

## 2026-12-23 05:01 UTC
- Final pipeline running (work/final.log). Run 1 (base/exact/control) 7 s OK; run 2 (256, all d, cert-q 500, 20 s) 158 s OK, all asserts pass.
  256 pairs: d=11 486 (alpha 324), 19 444 (296), 43 438 (366), 67 408 (272), 163 486 (398); planes all good.
- Wrote proofs/inert-h6.md (DATA and CONSEQUENCE placeholders to fill), work/mk_tables.py (log -> md table).
- Idea after pipeline: rerun 256 with certify cache for F_{xi_E} (independent of q) and cert-q 1000, 30 s, to raise certified coverage.

## 2026-12-23 05:12 UTC
- Pipeline DONE (work/final.log, 734 lines): base/exact/control 7 s; 256 158 s; 255+259+262 (q<=60) 519 s; 259r4+262r4 (2 sets/d) 161 s. All asserts pass.
  Every ordered pair: alpha exists <=> not(nu(xi)=nu(xi')=1); symbols -1 exactly at the two places over d otherwise; all planes have a good basis.
- Added certify cache (F_{xi_E} once per process). Timing a d=163 256 run with cert-q 1200, 30-40 s (work/cert163.log).
- proofs/inert-h6.md written except the DATA section. Next: DATA tables (work/mk_tables.py), results/inert_h6.txt (concat final.log, 256 part from the longer-cert run), REPORT.md.
