# Notes task 46
Wed Dec 23 05:01:59 PM UTC 2026 start: read pages.

## 2026-12-23 17:04:28 item 1 plan
- Read FIMR (arXiv 1110.6331) Sec 12 (Prop 12.1, Lemma 12.3, Cor 12.4, Lemma 12.5) in ~/dl/fimr.
- Derivation (mine): x = Tr g, n = N g, (g) = Q2' * (S0 primes). N3@2(g) = (x/q2)_L = (x,n)_{q2}. For v not in S0∪∞, v != q2:
  (x,n)_v = (x,-xiE)_v (n = -g^2 mod W when v | x; inert v gives extra -1 = (xiE/v)). Product formula twice:
  N3@2(g) = sum_{v | 2 d inf} (Tr g, -xiE N g)_v. Split v: (Tr g,-N g)_v = (g1,g2)_v by Steinberg (g1/u + g2/u = 1).
- TODO: local terms at 2 and d when F_W/L_w non-split; invariance under squares; data check.

## 2026-12-23 17:08:06 item 1 findings
- Theorem A verified numerically (60 q per d, all 5 d, g = totally positive generator, no pi): N3@2(g) = sum_{v|2 d inf} (Tr g, -xiE N g)_v. work/ex1.py.
- Invariance under g -> g h^2 (units): 0 changes in ~90 trials per v (work/ex2.py). PROOF found: Tr g * Tr(g h^2) = Tr(gh)^2 + N(g)(h - sigma h)^2 = A^2 - N(sg) B^2 (A = Tr(gh), B = 2b, h=a+bs) so (Tr g Tr(gh^2), N(sg))_v = 1. 
- Odd ramified v: phi_v(g) = (2/w)(g mod W / w); odd split: (g1,g2)_v (Steinberg); real: [g1<0][g2<0].
- Next: tables at v|2 by enumeration of finite group V_v (functions local_tables in laws/inert_kappa_field.py), ANF degree.

## 2026-12-23 17:13:33 progress
- Theorem A proved+verified. Local tables at v|2,d by enumeration of V_v (work/ex3.py): phi_v exactly quadratic (ANF deg 2) at every v, verified at 100 random g each. At split v and v|2: polarization = (g, sigma h)_{E_v} (work/ex4.py, 0 mismatches of 150); odd ramified (d=11,19,67): phi = (2/w)(g/W) affine.
- Pool of random elements must come from F.nf_get_zk() (small-coefficient powers of x lie in a non-maximal order: only even valuations of a-1 at 2).
- Plan: code in laws/inert_kappa_field.py: parts spin (item1+2, dump rows), link (item3), bias (4a on kappa-only scan d=67 to 3e6), pair (4b d=163 to 3e6 using spin dump).

## 2026-12-23 17:16:57 code state
- laws/inert_kappa_field.py: added circ() (refactor of gen_row), over, rel_trace, phi_at, local_table, anf, r2_bit, swinit, ray_bits, spin_job. work/ex6.py: all five d pass (N32 = sum phi direct and via tables; R2 via lam_D; kappa = P2+q3+R2+Phi+N31) at q<=3000.
- scan67 (kappa-only scan d=67 to 3e6, 2 workers) running in background -> work/dumps/scan67.txt, work/runs/scan67.log
- TODO: spin() main + link() + bias() parts, run to 1e6 at 5 d (dumps in work/dumps), d=163 to 3e6, write pages inert-kappa-4.md, results blocks, REPORT.

## 2026-12-23 17:22:51 runs started
- spin part done (laws/inert_kappa_field.py --part spin), tested small ranges at 19, 43, 163: all asserts pass. seqA.sh running (2 workers): d=43,19,163 [1,5e5],[5e5,1e6] then 163 to 3e6 in 5e5 chunks; dumps work/dumps/SPIN_{d}_{a..f}.json; log work/runs/spin.log. scan67 (kappa only, d=67, to 3e6) still running with 2 workers (log work/runs/scan67.log, dump work/dumps/scan67.txt).
- TODO after scan67 ends: seqB (d=11, 67 [1,5e5],[5e5,1e6]) with 2 workers.
- Then write parts link (item 3), bias (4a), pair (4b); proofs/inert-kappa-4.md; results; REPORT.
- Note: never use pkill -f with patterns present in own command line (killed my shell twice).

## 2026-12-23 17:26:36 status
- seqC.sh (3 workers, single sequence, 14 runs) running: log work/runs/spin.log. Do not launch other processes concurrently (classifier denied extra launches; limit 4 processes = parent + 3 workers).
- parts link, pair, bias written (laws/inert_kappa_field.py), untested. bias needs work/dumps/scan67.txt (done, 54298 q). Run link/pair/bias after seqC finishes.
- Literature: FIMR Sec 12 read (Prop 12.1, Lemmas 12.3, 12.5, Cor 12.4); arXiv search found nothing new on non-Galois involution spins.
- FIMR link: their (beta/D)_L with beta = Tr(alpha)/2 matches our odd ramified term (g mod W / w) for d=11,19,67; their alpha=1 mod 8 kills the 2-adic terms.

## 2026-12-23 17:34:27 first spin run done
- d=43 [1,5e5] 545 s (3 workers): 10384 q; Theorem A direct/tables/second table 0 failures; kappa=G+N31 0 failures; second choice: N31 changes at 5189, N32 at 0. Remaining 13 runs in seqC (~9 min each).
- proofs/inert-kappa-4.md drafted (theory part; data/item 3/4 sections to add). Foreground waits: use Bash until-loop (no leading sleep), Monitor events do not wake a finished turn.
- 2026-12-23 18:23:03 waiting for seqC: runs done 7/14
- 2026-12-23 19:20:48 all 14 spin runs done, bias (4a) and pair (4b) done: logs work/runs/bias.log pair163.log; link.sh running (4 parallel)
