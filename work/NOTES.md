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
