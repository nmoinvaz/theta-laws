# Task 27 notes

## 06:35 UTC
- Read inert-2.md Heegner section, proofs/inert-190.md, laws/inert_heegner.py, results/inert_heegner.txt.
- Data: y_(-m)/g+(m) = -2 (d=11,19,67), +2 (d=43,163) for P from ellsaturation(ellheegner).
- Plan: (1) GKZ Thm C hypotheses; (2) J_{2,d^2}[f] -> H = sum h_mu(4N tau) in S_{3/2}(4d^2) trivial char (theta at mu=0 gives
  character v_theta; N square); T(l^2) from Jacobi Hecke; plus-space E-part dim by mfinit d=11,19;
  d>=43: Waldspurger Cor 2 gives c(-m)=a_C g+(m) per class m=3,7 mod 8 (sign constancy by linear trick), one bit a_3=a_7 left.
- GKZ pdf downloaded to ~/dl/gkz/gkz.pdf (no pdftoppm; try Read with pages).

## 06:45 UTC
- GKZ text extracted to ~/dl/gkz/gkz.txt (pymupdf; text layer exists, math garbled; pngs in ~/dl/gkz-png). SZ in ~/dl/sz (journal pp 113-146), (5) on p.119 = Jacobi T(l) coefficient formula,
  p.120 Thm 5 (J_{k,m} = M^-_{2k-2}(m) as Hecke modules). GKZ: Thm C p.503, Heegner divisors p.499 (D fundamental, r mod 2N) and p.541 (conductor prime to N), c(n,r)=c(n,-r).
- KEY ARGUMENT (character of H=sum h_mu(4N tau)): sum_mu theta_mu(tau')=theta(tau'/4N) => u^T rho(gt)=v_theta(g) u^T for gt=(a,4Nb;c/4N,d); rho unitary
  => H(g tau)=v_theta(g)^-1 (c tau+d)^{3/2} H = trivial char since v_theta^4=1. H(m)=sum over roots mu of c => =2c(-m) for (-m/d)=1,d odd m.
- Hecke: SZ(5) at k=2 gives c(l^2 D)+(D/l)c(D)+l c(D/l^2)=a_l c(D).
- Waldspurger cross-class: sign constant per 2-adic class by linear trick; a_3 vs a_7 (m=3,7 mod 8) needs dim W=1 -> mfinit at d=11,19 only.

## 06:48 UTC
- work/space.py d top: d=11 (top 3000, 158 s): dim S_{3/2}(484)=20, dim V=4 (T(p^2)=a_p, p<=23), plus-space (m=1,2 mod 4 vanish): 2; plus & (-m/d)!=-1 (d|m allowed): 1; plus & (-m/d)=1: 1; no plus & !=-1: 2.
  => W = <g+> at d=11. d=19 running -> work/space19.out.
- work/jacobi_test.py: numerical test of H in M_{k-1/2}(G0(4N)) trivial char on E41|V_N (N=1,9,2,3). Debugging Cohen number H(3,N) fundamental disc detection.
## 07:05 UTC: wrote laws/inert_191_proof.py (steps hyp, char, space, data); testing; space19 running in bg
