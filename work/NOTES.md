# NOTES task 9
## 19:03 UTC start. Read README, sha-inert, inert-255, w8 notes/report/proof_256.
## 19:34 UTC MR paper downloaded ~/dl/mr/mr.pdf, text in ~/dl/mr_txt/mr.txt. Plan for (257): Sel_ur=Sel_{S0}(c) fixed; I in {ur,l}; parity; phi_q(xi_E)=0 iff P_E in 2E(F_q)
## 19:35 UTC PROOF PLAN for (257) found (route: MR 2010 Thm 2.7 (Kramer) + Lemma 2.9-2.11 + proof of Prop 3.3, not its hypotheses):
- Sel(E^D) in H^1(G_S,V), no cond at p|n (E(Q_p)[2]=0). A_c := Sel_{S0}(c) in W=H^1(G_{2,d},V) (dim 2), local conds at 2 (class c), d (D square), inf (0). Claim A_c={0,xi_E} (finite check per d).
- Base E_0=E^{D_0}, D_0=D/q', q'=-q p1, p1 prime inert in L with p1=-q mod 8 (Chebotarev, M_L cap Q(zeta8)=Q): F=Q(sqrt q') splits at 2 (q'=1 mod 8), d ((-q/d)=1,(p1/d)=1), ramified at inf (Delta_E<0 => Lemma 2.10(iv)), p1 (E_0(Q_p1)[2]=0 Lemma 2.10(ii)), q (Lemma 2.11). T={q}. Sel(E_0)=A_c. => d_2(E^D)=dim A_c-2dim phi_q(A_c)+1 = 2 if xi_E|q=0 else 0.
- Same group for all D: H^1_f(Q_q,E^{qu}) = <delta_1(T)+psi_q T> indep of u (psi_eps T = coboundary of T', Frob swaps T',T''). Then need Im_2(c) same line for 4 classes c (finite check: TODO).
- xi_E|_{G_q}=0 iff P_E in 2E(Q_q)=2E(F_q)-preimage (E good at q, E_1 pro-q). 
## 19:38 UTC finite data for (257) (work/s257_a.py): at all 5 d: W=H^1(G_{2,d},V) has 3 nonzero classes; local image at 2 of E^D for D=-3,-7,-4,-20 is the SAME line as E's (dim 1); A_c={xi_E} single class at all 4 classes (indices 11:1,19:2,43:1,67:1,163:0). So 'same group' follows from: lambda_2 indep of c, lambda_d=E's, ell_q indep of u=(-n/q) (cocycle formula delta_D(T)=delta_1(T)+psi_D T; unram twist class psi_eps T = coboundary of T').
- E^D(Q_q)/2 = <delta_D(T)>: T not in 2E^D(Q_q) as delta_D(T) restricted to inertia = psi_D|I * T != 0 (MR Lemma 2.2 proof: pro-l subgroup finite index => cyclic 2-Sylow).
- Next: write laws/inert_257.py (steps + ellrank check q<=5000 + 4E control), time ellrank.
## 19:39 UTC wrote laws/inert_257.py (lint clean); testing --X 300
## 19:40 UTC full run inert_257.py X=5000 started (3 workers) -> work/inert_257_run.txt (then copy to results/inert_257.txt). Goal 1 proof drafted mentally; need work/proof_257.md. Next: goal 2 exploration.
## 19:41 UTC inert_257.py X=5000 run passed (~2 min). KEY ADD: Chebotarev form. Omega={R:2R=P} is a V-torsor, Gal acts as S_4 (xi_E nonzero, H^1(S_3,V)=0 => N=M(1/2 P) has group V:S_3=S_4). P in 2E(F_q) iff Frob_q fixes a point of Omega; q inert in K => Frob odd in S_4 => transposition (fixes 2 pts) or 4-cycle (none). So rank 2 iff quartic G_d(X)=X^4-2a4X^2-8a6X+a4^2-4xP(X^3+a4X+a6) has a root mod q (pattern 1,1,2) else irreducible. Adding step to inert_257.py (edit only when no run is active: spawn re-imports file).
