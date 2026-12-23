# NOTES task 25 (base matrix from local data)

- 2026-12-23 06:05 UTC: started. Read inert-262, inert-local2, inert-h6, inert-256, inert-255. PS paper in ~/dl/ps25 (ps.pdf, ps.txt; §12.2 Weil pairing def, Prop 34).
- 2026-12-23 06:35 UTC: THEORY so far (nothing run yet).
  1. PREMISE CHECK: sum over v in S∪{∞} of a_v = inv_v(M*_v) is 0 by reciprocity (M* is a 2-cocycle on G_S, d M*=0),
     so A is NOT that sum. Must say so in the report.
  2. Correct decomposition (ξ = ξ_E trivial at every q_t, as in (256)): reference D_0 = 1 (E itself), ρ_1 = δ_4(P_E), T_v(1)=0.
     Then t(D) = Σ_{p|n} N_p + Σ_{v: ψ_v≠0} Φ_v(1,D), Φ_v(1,D)=T_v(D)+inv_v M_v, M=ψ_D∪b+c∪ξ', dc=ψ_D∪ξ.
     (proof: T_v(D)=inv_v M_v where ψ_v=0, reciprocity Σ inv M = 0). v ranges over 2, q_t, ∞ (D square at d).
     So A = Φ_2(1,D_0)+Φ_∞(1,D_0)+Σ Φ_q(1,D_0). Each term local, but individually depends on reps s_i and on T_v (R_0 data).
  3. Type A (ξ trivial at v): Φ_v(1,D) = (D, N α_𝔓)_{Q_v} + T_v(D); T_2=0 when ξ_E trivial at 2 (isotropy);
     T_q(D)=<r_q, λ_q> with r_q = class of a Q_q-rational half R_0 of P_E (needs P_E in 4E(F_q)-type info). TEST numerically.
  4. b_1: Φ_2(u,-u): type A: b_1=[(-1, α_𝔓)_{L_w}=-1] (since ξ|G_2=0, c_2=0, T_2(D)=T_2(D_0)). B1: same with β=Tr α+2η.
     B2: extra bit e(-1) to be found by data (cocycle property Φ(u,u'')=Φ(u,u')+Φ(u',u'')).
  5. Z/2 alternating: A alpha-independent; Σ_v (D_0,β_v) over v∈{2,q,∞} is alpha-independent (reciprocity).
- PLAN: (a) b_1 data: extend local2 fit to class c1 (n≡7 mod 8), test b_1 formula at all entries, controls.
        (b) (256): compute κ(q) for q≤1000, test candidate formula: κ = Σ_{v=2,q,∞}(D_0,α)_v-terms + R_0 term. 
- 2026-12-23 06:45 UTC: RESULT b_1: exp_b1.py (k=1, 48 sets, five d, classes c0,c1(n≡7),c2). b_1 = [(α, z_{-1})_{F_w} = -1], N(z_{-1}) = -1 exactly in L_w,
  at ALL 212 bases: A 67/67 (=(−1,α)_𝔓), B1 59/59 (also = (−1, Trα+2η)), B2 86/86 with eps=0 (b1^hz=0 everywhere). log exp_b1_all.log.
  Proof plan: type A: c_2=0, T_2(D)=T_2(D0), Φ_2=(D',N α_𝔓)_{Q_2}; B1: ξ'|G_2=0 so T=0, Φ=(D',β)_{L_w}, β=Trα+2η; B2: as local2 Step 5(d) with D' for -d,
  plus universal bit ε(-1) (additive in D' since Φ_2 is a 1-cocycle on classes; ε(5)=0 proved in local2); ε(-1)=0 is data (86 bases).
  NOTE: global norm z_D from rnfisnorm does NOT exist in general ((ξ,D)_w can be -1 at the two places over d, q) -> do not use Hasse.
  find_zD (digit BFS over uniformizer powers) in exp_b1.py gives local z with N z = D(1+O(w^9)).
- Next: constant A for (256) (exp2.py): S(α)=ℓ_2+ℓ_∞+ℓ_q over the 64 α, check α-invariance, then offset vs κ.
- 2026-12-23 06:40 UTC: KEY FINDING (d=19, q<=100, 7 pairs, both halves): kappa = S_aligned + [R_0 not in 2E(F_q)],
  S = (-q,α)_{𝔓_2}(+[type B at 2: (α,z_{-q})]) + [α<0 at a real place] + (-q,α)_{𝔔_1} + (-q,α)_{𝔔_2},
  𝔔_i = primes of F over 𝔮_i (deg 1, deg 2) selected by R_0 (R_0 in E(F_q), 2R_0=P_E): rho-bar_E = + rX*sbar, sbar=((X_R-t)^2-f'(t))/(2Y_R).
  S is alpha-independent (64 α) -- consistent with reciprocity. exp3.py, an4.py. Next: all d, q<=1000; d!=19 has type B at 2.
