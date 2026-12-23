# NOTES task 29

- 07:54 UTC start (date -u). Reading pages.
- 08:00 UTC read pages + REPORT25. Ideas so far:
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
    Primes aligned with H0 in E(Q_d). Kodaira type at d is III or III* (NOT I_0^*): odd valuation classes at d. Check numerically.
    Careful: T_1 not in 2E(Q_d) (component group Z/2), so the two halves H0, H0+T_1 differ in [H not in 2E(Q_d)]:
    alignment matters and flips with it, exactly like q = 1 mod 4.
- 08:07 UTC Item 4 prototype works: laws/inert_kappa.py (parts scan, sample, identity). Formula 0.02 s per q, ellrank ~10 s
  at q ~ 1e5. d = 11 scan to 3e5: 6547 q, kappa = 1 at 49.53%, 30 s on 4 workers. Matches ellrank at 18 + 8 q tested.
  Fixes needed: F built from c["xiE"] must be the representative used everywhere (tab[e] overridden in solve_q).
  Scan to 3e6 at d = 11 launched in background (work/scan11_3m.log).
- 08:13 UTC proofs/inert-base.md edited: Theorem 1/3/Cor 4 now unconditional, Lemma Q (item 2) added after Step 4,
  Proposition 5 (item 1) added in Step 5 B2. laws/inert_base.py: algebra part extended (q∘xi identities), d_data/d_term
  added for even k (not yet run), classes part k=2 branch via LL.pick_pairs259. Not yet run: algebra, k=2 classes, identity, sample.
- 08:35 UTC even k (item 3) works: classes --k 2 --d 43 : 8 sets with xi_E in G_T, 18 entries, 128 classes, 1248 twists, formula
  = fit at every class and both halves, failures 0. FINDING: the d-term Phi_d(D) = [symbols at aligned primes] + lam_d [H not in 2E(Q_d)]
  is 0 at every entry (both parts nonzero separately, mutants fail 256/256/512). Theorem 6 + Step 6 written in inert-base.md.
  At -alpha the infinity-term mutant fails 48/48. TODO: add check lam_d=1 iff v_{w_a}(xi') odd (needed in Step 6 (e)).
  inert_kappa.py: --nalpha > 1 and sample now check alpha with valid_alpha. Final runs: work/run_final.sh (identity qhi 3e5,
  scan 20000 nalpha 8, scan d=11 to 1e7, others 5e6, sample 100 per d in (1e3, 2e5], 12 at d=11 in (5e5, 1e6)) -> results/inert_kappa.txt.
  Do NOT run other heavy jobs meanwhile (4-process cap). Page skeleton proofs/inert-kappa.md has __DATA__ placeholder.
  Note: pkill -f with the script name kills the shell itself; use pgrep + kill by pid.
- 09:50 UTC DONE. All runs finished and spliced: results/inert_kappa.txt, results/inert_base.txt (algebra, classes k = 1, 2, 3 refreshed).
  Pages: proofs/inert-base.md (Prop 5, Lemma Q, Theorem 6, Step 6, check tables), proofs/inert-kappa.md (data). Report: ~/out29/REPORT.md.
  Item 5 not done. Phi_d = 0 in all data, unexplained. 35 of 97 entries of (259) hold xi_E (d = 43, 163 only).
- (old) TODO: sample part test, identity part test, other d, then proofs/inert-kappa.md, then item 1/2 in base.md + algebra checks,
  then item 3 (even k), item 5 stretch.
- One Bash call (heredoc into NOTES) was refused by the auto-mode classifier early on; use Write for NOTES.
