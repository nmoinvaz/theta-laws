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
