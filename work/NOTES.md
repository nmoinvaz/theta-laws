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
