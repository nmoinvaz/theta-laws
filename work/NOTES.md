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

## 06:57 UTC
- inert_191_proof.py: steps hyp (11,19 ok), char (passes: theta z-identity, E41|V_N N=1,9,2,3 H trans = v_theta^-1, Hecke SZ(5) k=4 check), data (d=11,19 ok: y/g+ = -2 both classes mod 8).
- work/out/data{19,43}.txt; space19 (work/space19.out) still running (p=7 done, dim V=4).
- TODO: data 43, 67 (67 alone, 4.4 GB), space step in script (rerun at d=11,19 for results file), clean junk lines in script, write proofs/inert-191.md, REPORT.
- Insight: g+|U(4) in V has pattern (+1 at m=3 mod 8, -1 at 7 mod 8) on odd m = wrong-sign form; only plus condition kills it. Waldspurger alone cannot fix a_3=a_7.

## 06:56 UTC
- data19 (49 m<=500, ratio -2 both classes), data43 (58 m<=600, ratio +2 both classes) done in work/out. data67 running (bg). space19 still running (p=11 done).
- Design for proof page: Thm C -> y_{-m}=phi_*(y_{D,r}) in E(Q)=ZP (phi∘w=phi because w=+1 and phi(0)=0 since L(E,1)=0, Galois conj P^c=w P);
  H=sum h_mu(4N tau) in S_{3/2}(G0(4N),1) via u-vector argument; b(m)=2c(D); Hecke SZ(5); W=<g+> at d=11,19; d>=43: Waldspurger+linear trick => a_3,a_7 constants, one bit left (P(d)).
- Jacobi T_2 (a_2=0): H(4m) = -(-m/2) H(m) for odd m, same pattern as g+|U(4) => explains why plus cond needed.

## 07:03 UTC
- data67 done (58 m<=600, ratio -2 both classes, 298 s, 626 MB). hyp passes for 11,19,43 (67,163 pending; AL only <=43). space d=11 passes in script (58 s); d=19 running (work/out/space.txt).
- GKZ p.558 (Chap V sect 2): Thm C eq (2) remains true for D non-fundamental but prime to 2N (via T_m, formula (3) p.542, Jacobi T_m same formula) => covers ALL odd m, d∤m, (-m/d)=1. D with (D,2N)!=1 "doubtless true" but not proved (needs main thm of [9] w/o (D,2N)=1 or Thm B w/o (D0,D1)=1). p.558 also: Thm A holds w/o coprimality (Chap II).
- Remaining: run hyp 67,163; wait space19; write proofs/inert-191.md; results/inert_191_proof.txt (concatenate step outputs); REPORT.

## 07:20 UTC
- proofs/inert-191.md written (draft complete). Waiting for space d=19 (work/out/space.txt). Then: assemble results/inert_191_proof.txt (hyp all d, char, space 11/19, data 11,19,43,67), fill time in Files table, REPORT in ~/out27/REPORT.md.
## 07:15 UTC: data step now includes non-fundamental odd m; rerunning 43 and 67 (bg), 11/19 done (work/out/data1119.txt). space19 still running (monitor b1vi3mkbq).

## 07:10 UTC (real clock; earlier entry times above were estimates and are ahead of it)
- waiting for space d=19 (started ~06:58), data43/data67 reruns (include non-fundamental odd m). proofs/inert-191.md drafted; REPORT after results.
