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
- 2026-12-23 07:00 UTC: (256) SWEEP DONE: exp3_1000.jsonl: all 206 inert q<=1000 with rank 2 (d: 11:42,19:44,43:39,67:36,163:45), 64 α each:
  κ(q) = S + [R_0∉2E(F_q)] holds for BOTH rational halves R_0 at all 206 (412/412); S α-independent at all.
  S = ℓ_2 + [α<0 at a real place of F] + (−q,α)_{𝔔_1} + (−q,α)_{𝔔_2}, ℓ_2=(−q,α)_𝔓 (type A, d=19) or (α,z_{−q})_{F_w}, N z = −q exactly (types B1,B2, d≠19).
  𝔔_i aligned by R_0: ρ̄_E = + rX*s̄_i, s̄_i=((X_R−t̄_i)²−f'(t̄_i))/(2Y_R) (short model Y²=X³+A4 X+A6, A4=-27c4, X=36x+3b2).
  q≡3 mod 4: S00=S01 (alignment irrelevant, c=(ξ',D0)_{𝔮_1}=0), R_0∉2E canonical = [P_E∉4E(F_q)]; q≡1 mod 4: halves differ, both alignment and T flip.
  Degenerate q (P_E ≡ 2-torsion mod 𝔮_1, only q≡3 mod 4): d=43 q=71; use alignment-free S.
  PROOF STRUCTURE (ξ=ξ_E): Thm K1: M_c(D)=t(D)+ΣN_p = Φ_2(1,D)+Φ_∞(1,D)+ΣΦ_{q_t}(1,D) (ρ_1=δ_4(P_E), T_v(1)=0, reciprocity of M=ψ_D∪b+c∪ξ').
  Φ_∞=[α<0] (proved: M_∞(c,c)=b_L(h_{i0}(c)); pair terms y1y2 cancel against c∪ξ'); Φ_q = (D,α)_{𝔔_1}+(D,α)_{𝔔_2}+λ_q(ξ')[H∉2E(Q_q)],
  H = half of P_E with ξ^{coord}=Kummer cocycle of H (so ρ̂_1|G_q=δ_2(H)); Φ_2: A,B1 proved; B2 b_1/ε(−1)=0 data.
  Scope: planes containing ξ_E only (v=0 sets). Premise: Σ_{v∈S∪∞} a_v=0 by reciprocity.
  NEXT: write laws/inert_base.py (parts: 256 sweep; b_1 all entries k=1,2,3; A at k=2,3 planes with ξ_E; law without ellrank r=2 v=0), then proofs/inert-base.md, results, REPORT.
- 2026-12-23 07:25 UTC: laws/inert_base.py written: parts sweep256 (DONE: 206 pairs, 412/412, controls fail, 72 s), classes (k=1 OK at d=19 Q=60; k=3 running -> work/classes_k3.log), b1 TODO (port exp_b1.py).
  k=2 (259): D nonsquare at d => extra term at d (ξ_E trivial at d for d=43,163; needs T_d, alignment at w_a,w_b) -> OPEN. Scope of A formula: planes containing ξ_E.
- 2026-12-23 07:55 UTC: THEORY details settled for proofs/inert-base.md:
  * Lemma G (gauge): changing reps s_i -> s_i γ_i changes ξ by dv, ξ' by dv', b by β = v∪ξ' + ξ∪v' + v∪dv' EXACTLY (no character), c by κ=ψ·gv, ρ_1 by d_1 w;
    then M~ = M + dμ, μ = c∪v' + κ∪v' (all cancellations checked mod 2), and ρ~_D = ρ_D + d_D w => T_v unchanged. So each Φ_v(1,D) is rep-independent: can use reps adapted at each v separately.
  * ξ = κ_{H_0} for a unique half H_0 of P_E (V^{G_Q}=0); ρ_1(g) = gR_0 − R_0, 2R_0=H_0. Alignment: u_i = s_i(√ξ) = ε·W̃_i(H_0), ε common sign (cocycle equality). Adapted reps at q: s_1=1 (P̄∩L=𝔮_1), s_3=φ̃ s_2.
  * Φ_q: c_q=0 (ξ|G_q=0), T_q=<δ_2(H_0), ξ'_q> = λ_q(ξ')[H_0∉2E(Q_q)] (two distinct Lagrangian lines), inv=(D,β_q)_q, β_q=α_{𝔔_1}N(α_{𝔔_2}).
  * Φ_∞=[α<0] any reps. Φ_2: A: T_2=0 (isotropy), (D,α)_𝔓; B1: T_2=0 (ξ'_2=0), (D,β)_{L_w}=(α,z_D); B2: (α,z_D)+ε_2(D), ε_2 hom on Z_2^×/□, ε_2(5)=0 proved (local2), ε_2(−1)=0 data.
  * Premise: Σ_{S∪∞} a_v = 0. a_v=Φ_v(1,−d) (Φ_v(1,·) is a homomorphism in the class of D).
  * Scope: ξ=ξ_E in the plane, k odd (D square at d). k even: extra Φ_d (open).
  b1 run in background: work/b1_all.log (k=1,2,3). classes k=1,3 results to be rerun into results files.
- 2026-12-23 08:30 UTC: laws/inert_base.py complete (parts algebra, sweep256, classes (r=2 full law; r=4 row consistency), b1). b1 all k: failures 0 (b1_all.log).
  final results run started: work/run_final.sh -> results/inert_base.txt (done marker work/run_final.done). Next: write proofs/inert-base.md, REPORT.
- 2026-12-23 07:15 UTC: proofs/inert-base.md drafted (Theorems 0-3, Cor 4, Lemma G, Steps 0-5); placeholder @@TABLES@@ to fill from results/inert_base.txt after run_final finishes
  (classes k=3 --r4 2 still running). TODO after: fill tables, fix typos (stray backtick at ε̄, "so given", product notation for symbol pair), cite V^{G_Q}=0 via E(Q)[2]=0 (Step 1 of 256),
  state Φ_2(1,D)=Φ_2(D0',D) for D0' square at 2, REPORT.md in ~/out25. NOTE earlier NOTES entry stamped 08:30 is wrong (real time ~07:05).
- 2026-12-23 07:35 UTC: results/inert_base.txt complete (run_final done). proofs/inert-base.md filled with tables, typos fixed (symbol pair as product, ς for complex conj, a_v section). 
  b1 totals: k=1 48 sets/48 entries; k=2 47/97; k=3 219/294 (439 entries); stretch bases A 522, B1 318, B2 384 (as local2). classes: k=1 48 sets 384 classes 2304 twists; k=3 6 r=2 sets (192 classes,1152 twists) + 10 r=4 sets (30 entries, 320 classes).
  Now: optional test of a_d as a symbol at d (d=43,163), then REPORT.md.
- 07:22 UTC: reran final (added a_d check d=43,163; other-α tests in classes and b1).
- 07:36 UTC: reran final with classes k=3 --r4 3 (all 15 r=4 sets of local2). After it: update tables in page (k=3 r=4 rows), write ~/out25/REPORT.md
