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
- 10:10 classes --k 2 full run done (127 s): at dα dropping Φ_d fails 80/80; coset test: 35 entries, 8960 α, whole coset enumerated, Φ_d=1 at exactly half (8960 of 17920 over both halves),
  stored α Φ_d=0 at 35/35. Output in work/run_k2.txt (to paste into results/inert_base.txt in place of k=2 block).
- Lit read so far: FIMR 1.1,1.2,10.1,12.1,12.2 (K cyclic totally real degree>=3 / involution case); KM Thm 1 + Sec 2.1 (Cohn-Lagarias conjecture quoted, no gov field for 16-rank);
  Smith 1607.07860 Thm 3.2 + Lemma 3.1 (full 2-torsion over k, F,F' fixed, d varies). None applies: E[2] has S_3 image; F'=xi'(q) varies with q (odd valuation at q_2).
- Plan md text: Lemma 8 (lines at d: v_{w_a}(beta) odd), Prop 7 (Phi_d(alpha l)=Phi_d(alpha)+v_d(N l); half coset), rewrite Thm 6 data statement, Step 6(e).
- 10:14 spliced k=2 block into results/inert_base.txt; md edits for Lemma 8/Prop 7 done in inert-base.md (check rendering later)
- 10:20 laws/inert_kappa_field.py scan part written (features per q, 17ms/q); test part TODO
- 10:14 started work/run_scans.sh (d=163,67,43,19 to 3e6, then 11 to 1e7; dumps work/field_<d>.txt, log work/scan_log.txt)
- 10:15 restarted scans with 3 workers
- 10:17 lit: also read KP 2201.13424 (Intro, Sec 8 remark: no gov fields for 16-rank, ref [26,Thm 3]); CKMP 1908.01752 intro; Smith 1702.02325 Thm 1.1
- 10:18 restarted scans (3 workers) with Fspin features (86 bits)
- 10:20 restarted scans again (odd-prime mask column added, dump col 10)
- 10:21 wrote Literature section in inert-kappa.md (needs anchor fix after data section title)
- 10:34 restarted scans with Nspin (normalized generators), 35 ms/q; field_163_v1 was previous run (kept in work/ as field_163_v1.txt - deleted by rm?)
- 10:50 test on d=163: governed pool nothing (z 4.05 vs null 4.0), +Nspin: z 59.9 (P2,F,Nspin0@3), chi2 6942 vs 30; kappa purity 0.85 on Nspin+P2,q16 (416 classes) vs null .53; scans for 67,43,19,11 still running (13 min each, d=11 ~45)
- 11:03 KEY: d=67 kappa = 1+P2+L4_1@2+F4_4@a2+Nspin1@3+Nspin3@2 EXACTLY at all 54298 q (explore_lin2.py, F2 linear solve); governed-only inconsistent
- 11:09 test part now has exact affine fit section; d=67: kappa = 1+P2+L4_1@2+F4_4@a2+Nspin1@3+Nspin3@2 exact; involution Nspin governed (chi2 11k-27k), cross-degree Nspin not (chi2 ~20); d=163 no exact affine fit with canonical bits
- 11:18 old dumps renamed old_field_*.txt; started run_scans2.sh (new features: ray bits Rd/Rs/R2, order 163,43,19,67,11) log scan_log2.txt
- 11:40 run_scans3.sh waits for d=43 then runs 19, 11 (new features); field_67.txt = old dump (exact fit exists, no ray bits)
- 11:55 d=43 test: parity z 117.8 (null 4.2) with Nspin, chi2 14330 (null 31); no exact affine fit; d=163 same type (z 59.9, chi2 7027). d=67 exact fit. Involution Nspin partially governed (chi2 ~7k-27k vs 2 gov bits) not exact affine; cross Nspin chi2~20 (null).
  Docs: inert-kappa.md has Literature section + data-section header text (needs per-d table + interpretation); inert-base.md done (Lemma 8, Prop 7). TODO after scans: assemble results/inert_kappa_field.txt, run tests all d, fill table, REPORT.
- 12:16 d=19 crashed on R2 (type A) -> fixed (ell2_bit); d=11 running; run_scans4.sh will rerun 19 and 67 after d=11 (log scan_log4.txt). inert_base.py: Lemma 8 assert added, k=2 block respliced.
- 12:26 waiting for d=11 scan (40+ min in), then run_scans4 reruns 19, 67; then tests per d (test<d>.txt in work/), assemble.py -> results/inert_kappa_field.txt, fill md table, REPORT
- 13:05 final test chain run_tests.sh running (163,43,19,67 then 11a/11b); key results: exact quadratic fit at d=43: only Nspin3@1 needed; exact affine at d=11,67: P2+qb1+Nspin3@1+Nspin3@2+Rs3@1+R2_3 (identical)
- 13:22 tests running (run_tests.sh); next: fill_md.py -> table; write md results/interpretation/stretch; assemble.py; final REPORT (draft in ~/out34/REPORT.draft.md)
