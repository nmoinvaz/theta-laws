# NOTES task 34

- 09:56 UTC start. Read inert-base, kappa, local2, 256, REPORT29.
- 10:05 KEY FINDING (item 1): Phi_d is NOT alpha-independent. alpha -> alpha*l, l in L(S,2) (all admissible alpha differ by such l,
  by Hilbert 90) changes (D,alpha)_{P1}(D,alpha)_{P2} by v_d(N_{L/Q} l) mod 2; e.g. l = d (v_P1(d)=1, v_P2(d)=2) flips it, while
  M_c, N_p (p|n split: (d/p)=(-1/p)... use -d) unchanged. So "Phi_d = 0 for all alpha" is false; it holds for a half-coset of alpha.
  Product formula check: sum_v (-d,D)_v = 0 and (-d,D)_d = -1. So Theorem 6 with Phi_d is consistent, Phi_d == 0 only for normalized alpha.
  Test added to inert_base.py classes_set: extra alpha = alpha*d at k even (counter 'no term at d at dα' must be >0).
- Lemma (odd valuation of Lambda_d at w_a): U_d, Lambda_d nonzero lines (c_d=2 for E and E^(D)); classes (N b, b), (N b, D b), b=th1-th2 in K_d.
  If v(b) even: b unit class in {1,u}; U_d nonzero => b ~ u, then Dbeta ~ 1 => Lambda_d = 0, contradiction. So v_{w_a}(b) odd. Proved.
- running: classes --k 2 --d 43 -> work/run_k2_d43.txt
- 10:06 RESULT item 1 (experiment): run classes --k 2 --d 43 with extra alpha*d: formula with Phi_d holds at alpha*d (assert pass), dropping Phi_d fails 48/48 pairs there
  (0 at stored alpha). work/explore_d.py: over whole coset (2^8 alpha per r=2 set) exactly 128 of 256 have Phi_d=1. nu is linear on kernel.
  Alignment (i1,i2,in2E) at d is T-independent: d=43 [(0,1,0),(0,0,1)], d=163 [(1,0,0),(1,1,1)]; stored alpha odd at index (1,1) of the two pairs when lam_d=1,
  so vanishing at stored alpha = two convention coincidences (one per d), not a theorem. Conclusion: premise "Phi_d==0" false for general alpha; prove coset law instead.
- Literature in ~/dl/lit34: 1110.6331 (FIMR), 1611.10337 (KM), 1607.07860 (Smith governing fields 4-Selmer), 1702.02325 (Smith 2^inf), 1908.01752 (CKMP neg Pell). To read.
- TODO: (1) add coset test to inert_base.py, update inert-base.md Thm 6/Step 6, rerun classes k=2 (+k=1,3?) results; (2) read papers; (3) laws/inert_kappa_field.py; (4) REPORT in ~/out34
