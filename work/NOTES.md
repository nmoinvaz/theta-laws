# NOTES: review of proofs/inert-255.md (law 255)

## 16:48-17:10 UTC  Reading pass 1 (by hand; verdicts provisional)

Re-derived each claim. Conventions: dc(s,t)=s c(t)-c(st)+c(s) (mod 2 signs vanish); cup (a∪b)(s,t)=a(s) s b(t).

Step 1  follows. H^1(Q_p,V)=0 (norm Q_{p^3}^x/sq -> Q_p^x/sq is iso: val 3 odd, norm F_{p^3}^x->F_p^x onto, odd degree).
  V (+) F_2 = F_2^3 = Ind, so H^1(Q,V)=ker N on L^x/sq. OK. L=P^3 (tame, e=3) at 2, d=P^2 Q: 3 primes, matches rank 5 = 1 unit+1 tors+3 S-units.
  Local image dims 1 at 2 and at d: |E(Q_v)/2| = |E(Q_v)[2]| |2|_v^-1. OK. E(R) connected (one real root). OK.
  Gap-a (latent bug, not triggered): selmer_step `want = len(polrootspadic)+[v==2]`; dim E(Q_v)[2] is 0,1,2 for 0,1,3 roots, so 3 roots would give 3 not 2.
  Gap-b (not a soundness issue): basis of F(S,2) in inert_cassels.selmer_fields adds Cl[2] gens g^(c) with (x)=g^c, but F(S,2) needs Cl_S[2];
        they differ when S-primes span a proper nonzero subgroup of Cl (d=163, Cl=Z/4). Only affects *finding* alpha, which is checked directly after.
  Ш^1_S(Z/2)=0 also for S'=S+{p}: a char involving p is ramified at p so not locally trivial there. OK. Ш^2 via Poitou-Tate (NSW 9.2.3) OK.
  Not stated: Ш^2_{S'}(V)=0 needs the extra primes p to have H^2(Q_p,V)=0 (true: dual to V^{G_p}=0, Frob 3-cycle). Fine.
Step 2  follows (PS alternating for elliptic curves, polarization from rational point). Citation has no theorem number: UNVERIFIED (Annals, not on arXiv).
Step 3  cochain algebra rechecked: sigma._D x = sigma x + psi(sigma) 2 sigma x since -x = x+2x on E[4]. dc = psi ∪ xi_1 follows (2rho=xi_1 exactly, choose rho_0 so).
  dM = psi∪db + dc∪xi_2 = psi∪(xi1∪xi2) + (psi∪xi1)∪xi2 = 0. OK. Reciprocity for M on G_S'. OK. Local terms at S: v=inf gives 0 since H^1(R,V)=0.
  tau_v unramified outside S' (iota injective on H^1(I,E[2])). OK.
Step 4  rechecked: c' = c + psi * sigma e_1 is a cocycle on G_p (verified by expansion), dh = xi_1∪xi_2 on G_p, h(phi^3)=0. inv(psi∪beta)=beta(Frob) for psi ramified, beta unram (Hilbert symbol). OK.
Step 5  rechecked: db_L = y_2∪y_1 (4 cases), d(y1y2)=y1∪y2+y2∪y1 so db'_L=y1∪y2. Transfer commutes with d. y_k(h_i(g)) = xi_k(g)_{g(i)}. Cor identity OK.
  Surjectivity onto Gamma_0: V absolutely irreducible over F_2, H^1(S_3,V)=0 (V free over Sylow Z/2). OK.
  Needs N_{F/L}(alpha)=xi_2 only mod squares of L (z^2=N(alpha) works). Fine.
  Two primes over p alike: (alpha/P)(alpha/P')=(N alpha/p)=1 since xi_2 trivial locally. OK.
Step 6  rests on the script (checked below).
Step 7  assembly OK. Needs s semantics (to read in PARI doc).
Corollary: Ш[2]∩2Ш=0 => Ш[2^inf]=Ш[2] needs also Ш_div[2]=0 (true: Ш_div[2] ⊂ kernel of pairing). BT Thm 1.1 hypotheses: to read.
  Uses Rubin (L!=0 => Ш finite) implicitly in the odd case, not cited.

## 17:05 UTC  Numerics so far
- BT arXiv 2506.03465v2 read (extracted text in ~/dl/bt_txt): Thm 1.1 = E/K CM, any prime p, corank Sel_{p^inf}(E/K)=0 => ord L(E/K,s)=0; "in particular if E descends to Q, (1.1) holds" (the Q statement). Matches the corollary's use. The text has NO "Annals" mention (arXiv v2, Oct 2025): "to appear in the Annals" is unsupported by what I read.
- PARI doc (online, pari.math.u-bordeaux.fr/dochtml, ellrank): s = "(even) rank of Ш[2]/2Ш[4]", "computes unconditionally" C (Selmer rank), T, s; r2=C-T-s. So t=[s=2] correct reading when C=2.
- t_step7.py: ellrank at the 8 base cases at effort 0,3,8: all identical to the proof's table.
- t_step6.py (own code, only P_d from docs): d=43: F=L(sqrt xi_1) (xi_1=class of 1st point on E^(-11)) is a sextic subfield of Q[x]/P_43, the other two Selmer classes are not.
  Over F, P_43 = 2+2+8, alpha = disc of a quadratic factor: (alpha) square ideal, rel. disc of F(sqrt alpha)/F has norm 2^4, alpha<0 at both real places,
  N_{F/L}(alpha) is Selmer class #1 != xi_1 (#0). 1000 cell primes (to 27733): P_d pattern == F(sqrt alpha) pattern at all 1000 (501 [6,6], 499 [3,3,3,3]).
