# NOTES (theta side of (15), (21))
- 23:05 started; read README, proofs/cubic.md, proofs/congruent-hexagonal.md, c1.py
- 23:19 plan: cube trick. t_p^3 clean on theta side (Ẽ^3=E_{p-1}^2, gamma^3=-pibar1); RVZ squared congruence kills mu3 ambiguity; product t_p t'_p cube-root free; c^{-j}=A/c^{-2j}. Rosu L6.4 gives eta(z_R)/theta0 so multiplier cancels.
- 23:3x  VERIFIED (t_rosu64.py): eta(z_R) = (-1)^((p-1)/6) * conj(pi1) * theta_0(tau), 12/12 primes p=1 mod 18 <400 (ctl +pibar1 fails). pi1=c+d*w from setup().
- VERIFIED (t_rvz_norm.py, t_ident.py): d^k eta(w)/eta(w) = a_k(0) rho^k, rho^3 = -Gamma(1/3)^18/(2^15 pi^12), k=3,6,9,12 (a_k from RVZ Thm3 recursion, B_n=a_3n(0)). PSLQ 60 digits.
- Exact: R_p = -chi(6)^-1 pibar1 eta_chi(z_R)/eta(z_R). With gamma_p=g/p^(1/3), gamma_p^3=-pibar1:
    3sqrt-3 w^((a+1)/3) t_p = chi(6)^-1 gamma_p eta_chi/eta ;  3sqrt-3 w^(-(a+1)/3) t'_p = chibar(6)^-1 gamma_p^2 etachibar/eta
    product: 27 t_p t'_p = pibar1 eta_chi eta_chibar/eta^2 (cube-root free)
- Concern: S_p=0 at 49/127 primes -> (21) via product trick fails there (needs eps3 pinned another way).
- 23:30 s1_level.py: Ann(1/p^2)=(pi1^2) 21/21 (p=1 mod 9, <800), control pibar1^2 0/21; 6p^2 Lambda = mu Z[w], mu = (1+w)*2 sqrt-3 pi1^2 at 21/21 -> x1 = c w + d = conj(mu)/2 = w sqrt-3 pibar1^2.
  s1b_formal.py: term bijection exact 81702/81702, ctl 0 and 27234. s1c_numeric.py: rewriting + R_p = -chi6^-1 pibar1 eta_chi/eta(z_R) numerically.
- 23:5x KEY RESULTS (explore1/2.py, 19 primes <700, all hold): with w1 = omega mod pi1 (prime |pi1 canonical), pibar1 -> (c-d)-d*w1:
    j!^3 * pibar1 = -1 (Stickelberger cubed);  A := Hasse = C((p-1)/2,(p-1)/3) 4^((p-1)/3) (-1)^((p-1)/6) = (3/p) pibar1 (=E_{p-1}(E,w0) mod p, E: Y^2=4X^3-1, w0=dX/Y, E6=-216, E4=0);
    rho_alg := rho (2 pi i/lambda)^2 = 1/2 exactly (rho_alg^3 = 1/8, lambda>0), so [d^k eta/eta](E,w0) = a_k(0) 2^-k;
    cube1: t^3 = pibar1 B9^3/(81 s3 A^2); cube2: t'^3 = -pibar1 B18^3/(81 s3), s3 = 2 w1+1;  eps = Legendre(s3' / p), s3' = -s3;
    (15),(21) as in README with omega read mod pibar1 (s3' = 2w1^2+1 = -s3).
    PRODUCT: 27 t_p t'_p = B9 B18 mod p (theta side, no cube roots).
  Cube structure: F_chi^3 E_{p-1}^2 == (D^j F)^3 ; F_chi F_chibar E_{p-1} == D^jF D^j'F as q-series mod p => weight repair by level-1 E_{p-1} only.
  Single line needs E_{2j,chibar}: c^{-2j} defined up to mu3 -> delta in mu3. RVZ squared congruence (N1) kills delta for (15); (21) at t_p != 0 via product; at S_p=0 primes gap (N2).
- 23:35 s5_theta.py (39 primes <1600): T1..T9 all hold with controls failing; 19/39 primes have B9=0 (t_p=0) -> (21) there needs N2.
  s2_coeff.py: F_chi=D^jF, F_chibar=D^j'F mod P (12/12, ctl 0); psi(a)a^2j=1; p*B_{k,psi}=-1 mod P (12/12, ctl 0).
  s2_mod.py: F_chi(gt)/F_chi(t)=chi(d) F(gt)/F(t) on Gamma_0(576 p^2) (5/5, ctl 0); E~(gt)=psi(d)(ct+d)^k E~(t) on Gamma_0(p) (3/3, ctl 0, outside 0/1).
  s6_p2.py (p<=199): Gamma_p(2/3)^3 rho = 1 mod p^2 (8/8), cube lines C1,C2, product C3, (15),(21) mod p^2 8/8. Running to 330 -> work/s6_p2.log
  Logic: cube level (E_{p-1}^2 repair) + RVZ up-to-sign (N1) => (15) with sign. (21): product with (15) when B9!=0; N2 otherwise.
  Mod p^2: delta~ in mu3(Z/p^2) reduces injectively mod p, so mod-p lines + cube mod p^2 => lines mod p^2 (given GK identity).
- 23:45 All check scripts run via work/RUN_ALL.sh -> work/out/*.txt (s6_p2 330 still running). Added v_norm (a_k(0)rho^k to k=60: 21/21), v_hasse (E_{p-1}=Hasse 14/14; a_p=(3/p)(pi1+pibar1) 12/12), s3_dedekind (8/8, ctl 0).
  Decision: verdicts: S1 proved; S2 proved assuming Katz comparison as in proof of (5); S3 proved; S4 cube-level period proved, mu3-phase = N1/N2; S5 (15) proved assuming N1 (RVZ up-to-sign), (21) assuming N1 where B9!=0 else N2; S6 mod p^2 given S5 + Gross-Koblitz identity Gamma_p(2/3)^3 rho=1 (checked) .
  Next: write ~/out5/REPORT.md (+ copy to work/REPORT.md).
- 23:50 REPORT.md written (~/out5/REPORT.md, copy in work/REPORT.md). Verdicts: S1 proved; S2 proved assuming N0 (Katz/GMR as in proof of (5)); S3 proved; S4 cube/product level proved, mu3 phase open; S5 (15) proved assuming N1 (RVZ up-to-sign), (21) assuming N1 where B9!=0 (20/39 primes<1600) else N2; S6 mod p^2 given S5 + N3 (Gross-Koblitz, checked 10/10).
  Not done: pure period (cubic Matthews formula); N4 eps=(sqrt-3/pibar1)_2 only checked 39/39.
  explore3.py: E~(E,w0,P)^3 in K at p=7 ((27/7)(1+3w)); inconclusive at p=19 (needs >1e20 denominators).
- 23:58 Final: fixed unit-choice text (all six units of mu work; s1_level now prints it), REPORT.md copied to work/REPORT.md. Done.
