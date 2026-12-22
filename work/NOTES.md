# Notes, task 14
- 2026-12-22 21:49:23 start: read proofs/inert-257.md, work/ref/inert-258.md, inert_257.py, inert_258.py
- 2026-12-22 21:54:05 read MR §2-3 (Lemma 2.10/2.11/3.2/Prop 3.3), BT Thm 1.1; derived: Sel = {x in S^T : mu_q(x)=m_q*lambda_q(x)} 
- 2026-12-22 21:57:22 ellrank is fast (0.03s) at k=3 twists. Plan: engine = generators of L(S,2) (class no. 1), linear algebra over F2; mu_q=chi1 at deg-1 prime, lambda_q=v_{q2} mod 2, m_q=chi(f'(theta1)); Sel={x in S^T: mu=m*lambda}; law = a-v+k-rank[Phi;X]
- 2026-12-22 22:00:53 read PR (Prop 2.6, 4.10, Thm 4.13/Rem 4.14). Theory settled: Sel = ker of (mu+m*lambda) on S^T; Lambda=loc(S^T) Lagrangian in sum of hyperbolic planes l_q+U_q; C symmetric from reciprocity, zero diag from Kramer parity per circuit; v>0 needs classes x_sigma on circuits of phi. Next: write laws/inert_261.py engine
- 2026-12-22 22:02:08 engine+law() in laws/inert_261.py works: law==direct==ellrank for all sets k=1,2,3 at d=11,43 (q<=100), symmetric+zero-diag asserts pass. Next: m_q vs local_image check, main harness (ellrank, n!=1, controls), then stats/application/stretch, then work/inert-261.md, REPORT
- 2026-12-22 22:03:27 main harness works (d=11 k=1..3 pass). Launching full run all d k=1..5 -> /tmp/run261_main.txt
- 2026-12-22 22:05:19 main run d=11,19,43 k=1..5 q<=100: all law=direct=ellrank, n!=1 0 failures, controls fail. d=43 k=4 uses |sigma|<=3. Next: stats (c-matrix on larger pool, MC null, model dist), application (BSD), stretch, proofs doc
- 2026-12-22 22:08:11 full main run (all d, k=1..5, q<=100) passes, 202s. Application timing OK (ellL1 5s at N=4e12). Writing stats/app/stretch steps now
