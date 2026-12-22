# NOTES
- 2026-12-22T21:44:51Z start; reading files
- 2026-12-22T21:45:11Z read proofs 255/256/257, scripts inert_256_proof.py, inert_256_q.py, ref/law_256_q.md. Next: fit helpers, MR download, plan
- 2026-12-22T21:48:51Z plan: (1) rewrite laws/inert_256_q.py with all steps + mutants, (2) explore kappa affine/reciprocity in work/, (3) kappa(q) tests. MR pdf in ~/dl/mr/mr.pdf
- 2026-12-22T21:59:43Z work/explore1.py: kappa_c for every norm solution (fixed missing __main__ guard)
- FINDING (explore1, d=11 q=13): for ALL 64 solutions of the norm condition (no valuation condition), the 8-vector kappa_c(alpha)
  (t + sum_{p|n} S_alpha(p) at the 8 base cases) is const + a character of G=(Z/8)^x x {+-1} (8 distinct vectors, 8 alphas each).
  So affine in class; the shift alpha -> alpha*chi, chi in <-1,2,q>, moves the character by (chi/p). Good alpha = those with character 0.
  Plan item 2: test affine at all 48 pairs; test local normalization of good alpha at 2, q; theory: local term bilinear in psi_v.
- 2026-12-22T22:06:19Z wrote new laws/inert_256_q.py (steps+mutants); testing on d=11 qmax 40
- 2026-12-22T22:06:52Z full run of inert_256_q.py started -> results/inert_256_q.txt (test on d=11 q<=20 passed, 15 mutants fail)
- 2026-12-22T22:15:29Z inert_256_q.py rewritten, full run passed (216 s, 48 pairs, 21876 twists, 15 mutants fail at all 48, 0 ellrank fallbacks); output in work/q_run.txt (to copy to results after final rerun). THEORY item2: derived (P1) t(D)=sum S(p)+K+Psi_2(c2)+Psi_q(cq) separable (reciprocity of M with base P_E), (P3) CM isogeny sqrt(-d): t(-dD)=t(D) => kappa(c+g0)=kappa(c)+const, g0=(5 mod 8, nonres at q); => kappa affine in c (proved, draft); 8 base cases -> 4 needed. (P2) b|G_q ramified iff alpha odd at deg-1 primes over q (norm from Q_{q^2} even). TODO: kappa script (affine check all 64 sols, 48 pairs; y vs valuation parity), P vs alpha_q compare at 5 stored P, item 3, md rewrite, report.
- 2026-12-22T22:18:49Z cmp_old: P-based S == alpha_q-based S at all 15 old pairs on all cell primes <=20000 (diff 0); same kappa. Adding compare step to inert_256_q.py. Theory refined: general P1: t(D)+t(D0)=sum_{p|D'}S(p)+Phi_2(c2(D0),c2(D))+Phi_q(cq(D0),cq(D)); P3 gives Phi_2(c2,5c2)=a const, Phi_q(cq,-cq)=y const => kappa = A + x[c2 in {3,7}] + a[c2 in {5,7}] + y[cq=-]; 4 base cases (n=1,7,5 mod 8 with (n/q)=+; n=1 mod 8 with -) suffice, other 4 are checks. Writing laws/inert_256_kappa.py
- 2026-12-22T22:20:13Z kappa script works (d=11 test). Launched full runs chained: inert_256_q.py -> work/q_run2.txt, inert_256_kappa.py -> work/kappa_run.txt
- 2026-12-22T22:27:14Z results/inert_256_q.txt written (281 s, 48 pairs, 21876 twists, 15 compare lines). kappa run in progress. explore2.py ready (dictionary test b vs valuations/signs) run after kappa.
- 2026-12-22T22:28:43Z kappa run done (204 s): results/inert_256_kappa.txt; all 48 pairs: 64 solutions affine, b3=parity of val at deg-1 primes, four-base-case alpha* works. Next explore2 (dictionary b vs valuations), explore3 (item 3).
- 2026-12-22T22:35:21Z explore4 locality: b2 fn of 2-adic class of alpha (0 viol), b3 fn of q-adic class (0), b1 fn of (2,d,inf) classes (0 viol; (d,inf) alone not enough) at (11,13),(163,5),(43,19). explore2: b2 NOT linear in valuations/signs (2 totally ramified in F, F_w/L ramified). Running explore3 (item 3) qmax 1500.
