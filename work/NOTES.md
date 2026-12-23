# Task 53 notes

- 20:25Z start. Read cubes.md, pairs.md, ramified.md, brandt.md, families.md cell, duodecic.py.
- Early identity (to verify): B(psi)*B(psibar) = T_psi*T_psi^5 = N(beta_psi) (from A*A' = beta1*beta5*Q^2, A=U1U7, A'=U5U11).
  So sign(B(psi))*sign(B(psibar)) is known from (202)/(212). Open: one sign.
- psi = psi3*psi4 (cubic x quartic); psi^7 = psi3*conj(psi4); psi^6 = Legendre symbol (quadratic twist).
- 20:30Z literature: downloaded ~/dl/t53 (Rosu 1711.03200, 2006.13097, Asai 0707.3711, Gurak). No source gives sign. Rosu 1711 Prop 4.14/Cor 4.16: cubic Gauss sum G^3=J=-p*pi gives cube root only up to omega^k (Kummer/Heath-Brown-Patterson).
  Davenport-Hasse: G(psi)G(psi*rho)=psibar(4)G(psi^2)G(rho), psi^7=psi*rho -> candidate source of sign bits (psi(4)=phi(2) sextic symbol of 2).
- Plan: data per prime: B_1 (a=1/7), B_5 (a=5/11), T=B_1*B_5?; arguments of U_h; bits.
- 20:36Z PROVED: B(psi)B(psi^5)=N(T_psi)=x^2-3y^2 (A*A'=(U1U11)(U5U7), cube + (194)); data 101/101 primes (p=1 mod 36 only nonzero), p<12000. work/dlib.py, gen_primes.py, rows.json.
  DATA: |B| prime factors all 2,3,+-1 mod 12 (norm from Z[sqrt3]); inert primes only squared. Hypothesis B=s*nat(|B|), nat=narrow sign (-1)^v2 * chi_-4(odd part); s=+-1 one sign per (p).
- 20:36Z gen of p<50000 running (work/gen.log). Next: feature library (12th-power residue symbols at P with zeta12->s), F2-linear fit on sign and on s.
- 20:41Z HIT: s=sign(B)*nat(|B|) = Legendre((w1+i)/p) (i^2=-1 mod p, w1=omega mod pi_p) fits 100% fit(p<12000, 327 cases) and holdout (432 cases, p<30000) both a=1,5. Equivalent: B/(-2)^v2(B) = eps mod 4. Need polarity check, p<50000, controls, composite n.
- 20:42Z polarity: s = -eps, 759/759 (p<30000). Same law holds at order 4 (a=3): beta=U3U9/(c pib), 775/775. Law: B/(-2)^v2(B) = -eps mod 4, eps=((w1+i)/p). Next: composite n gen (work/gen_comp.py), controls, p<50000, write laws/duodecic_sign.py
- 20:45Z p<50000: s==-eps 1209/1209 (a=1,5). PROVED: eta(N)=1 for N=x^2-3y^2 (eta(m)=m/(-2)^v2 mod 4), so eta(B1)=eta(B5): one bit per pair. gen_comp running (work/comp_a.json, comp_b.json).
- 20:56Z composite n=pq (both 1 mod 12), per class (a,b): odd,odd -> eta=(+)eps0*eps1; odd,{4,8} -> eta=-eps0*(p1/p0) (cubic partner) => conj eta=(-1)^{|n1|} (n2/n1) prod_{n1} eps_p, n1=primes a odd. Classes a in {2,10,6} partner need lambda_q-type bits (best 0.65). data work/comp_a.json,comp_b.json.
- 20:57Z FULL composite law (a-classes: n_o=primes a odd (order 4,12), n_s: a in {2,6,10} (order 2,6), cubic a in{4,8}): eta(B)=(-1)^{|n_o|} (n/n_o' / n_o Jacobi, i.e. (prod of non-odd primes / n_o)) prod_{n_o} eps_p prod_{a in 2,6,10} lambda_p [SC.local_sign]. work/chk_comp.py: 9974/9974 on comp_a (n<12000, 2765 cases) and comp_b (12000-40000, 7209), incl p=7 mod 12 partners. TODO: 3-prime n, controls, final script, docs.
- 20:58Z |B| norm-shaped 9974/9974 composites too. Lemma: m in N(Z[sqrt3]) iff |m| norm-shaped & m/(-2)^v=1 mod 4 (PID). Law form: B = eta*N(gamma). Gurak Prop.1 (p.346) Jacobi sums of order 12 read; no sign of B. Running 3-prime gen (comp_t.json). Next: write laws/duodecic_sign.py
- 20:59Z laws/duodecic_sign.py written (lint-checking); comp_t.json (126 triples, 8517 cases) built
- 21:00Z launched work/run_all.sh (5 commands -> results/duodecic_sign.txt, times in work/times.txt)
- 21:02Z restarted run_all (added o4 check eta(B12)=eta(B4), control totals). Next: docs/cubes.md edits after results; REPORT
- 21:06Z 3-adic form B/(-3)^v3 = eta mod 3 holds 18491/18491 (comp data); added to script; relaunched run_all. Also found: A=U1U7 = c*B*omega^k*g(chi^8)^2/p^(2/3) with g cubic Gauss sum (a=1, 11/12 phase 0) - sign of B = relative sign of A vs g^2.
- 21:08Z clean relaunch of run_all (earlier killed runs left junk in results file)
- 21:10Z added search mode to script (F2 bits search, fit<FIT held out to TOP); relaunched run_all with 6 commands
- 21:16Z run_all in progress (primes 12000-50000 running). Draft: work/sec263.md (fix eta backtick), delta_p=(-1)^((p-1)/12)((1+s)/p), s^4=w1 (345/345). Gauss: A=cB w^k g(chi^8)^f/p^(f/3) k in Z/3 (a=1,5, ~80 primes) -> B sign meaningful rel. to cubic Gauss sum. Literature: Berndt-Evans PDF URL 404, skipped.
- 21:23Z renamed eps->delta, added dp_s check, new docstring; clean relaunch of run_all (6 commands); prelim results copy in work/results_prelim.txt (all counts same expected)
- 21:32Z waiting on run_all (clean run). Prepared work/apply_docs.py (parse results) and work/build_docs.py (section 263 text). After results: build section, edit cubes.md bullets (194)/(196), append section, count math exprs (<1000), write ~/out53/REPORT.md. Suggested edits for other pages: status3.md (194) row + new (263) row; families.md line 134 'At order 12 the sign stays open'; README (263) mention.
- 21:49Z all 6 result blocks done (exit 0). cubes.md: bullets (194),(196) edited, section 'The sign at order 12' appended (602 inline math + 12 blocks). Remaining: REPORT, final notes.
- 21:50Z DONE: REPORT written ~/out53/REPORT.md; all files in place. Nothing committed.
