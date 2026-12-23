# NOTES task 29

- 07:54 UTC start. Reading pages.
- ~08:40 UTC read pages + REPORT25. Ideas so far:
  * Item 1 (eps_-1 = 0, type B2): global argument. Take xi' = xi, b = q∘xi (d(q∘xi) = xi ∪ xi), R = psi∪(q∘xi) + c∪xi,
    a global 2-cocycle. t(D) = <xi, xi> = 0 (alternating). At p | D' cell prime: gauge xi|G_p = 0, so inv_p R = 0.
    At infinity: M_inf = 0 (y + y). At q: equal classes, Phi_q = 0. So Phi_2^{xi,xi}(D0, D) = 0 for any class of D/D0 at 2.
    In B2, b|G_2 = btilde + q∘xi, so entry Phi_2 = symbol + Phi_2^{xi,xi}. So eps = 0 for every D, all d, any plane.
    Gauge check: q(xi + dv) = q(xi) + beta (Lemma G beta with v = v', xi = xi'), verified by hand.
  * Item 2: (D, xi')_{q1} = (f'(theta_1)/q) since v_q(D) = 1 and the class of T_1 is (f'(th1), th1 - th2), f'(th1) = N(beta).
    Square iff T_1 in 2E(F_q). E(F_q) is cyclic of order q+1 (supersingular, E[2](F_q) = Z/2), so iff q = 3 mod 4.
    Needs lambda_q(xi') = 1.
  * Item 3: at d need xi_E trivial at d (d = 43, 163 only; at 11, 19, 67 the lines U_d != Lambda_d so xi_E not in Sel).
    Phi_d(D) = [(D,a)_{Pa} (D,a)_{Pb} = -1] + lambda_d(xi') [H0 not in 2E(Q_d)], (D,a)_P = (-1)^{v_P(a)}.
    Primes aligned with H0 in E(Q_d). Kodaira type at d is III or III*, so classes at d have odd valuation. Check numerically.
  * Item 4: per-q formula needs alpha in F(S,2). F is fixed (independent of q): use bnfsunit. H by quartic roots mod q.
- Note: one Bash call (cat >> NOTES + sed) was refused by the auto-mode classifier. Using Read/Write/Edit for files.
