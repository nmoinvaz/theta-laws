# NOTES task 8 (q-family law 256)

## 17:34 UTC start
- Read README, inert-255.md, inert_255_proof.py, inert_cassels.py, w7 notes/report. Plan: (1) inert_256_fit.py, (2) inert_256_proof.py, (3) work/proof_256.md, (4) which q.
- Family m=qn or 4qn, n odd squarefree, odd primes of n in cell of (255) (p split in K, a_p odd, p!=d,q). q inert in K => (-m/d)=+1 (class at d is a SQUARE here, not the nonsquare unit of 255).
- Changes needed at q (to state in proof_256.md): S={2,d,q,inf}; H^1(Q_q,V) has dim 2 (L x Q_q = Q_q x Q_q2), local image dim 1 depends on (-n/q); D' must be square at q too => compare D,D0 in the same class at 2 AND same (-n/q): 8 classes.

## 17:40 UTC findings so far
- w7 pickles: i1 (index of xi_1 in sel list = combos over gens [S-units, fu, tu] of L(S,2)) recovered: (11,13):1 (19,13):3 (43,19):3 (67,11):1 (163,5):0. Each is the LEAST index among the 3 Selmer classes, and each is the class of a point on some family twist (163: m=20 gives class #1, so m_0 for #0 is another twist).
- beta is only determined mod the kernel of the symbol map (3-dim), and F(sqrt(chi beta)) depends on the pivot choice; to hit stretch_polys, replicate fit.py: qs=10^5+977i (80 primes), kernel basis via f2_kernel, pivot solution (free vars 0).
- Plan: laws/inert_256_fit.py holds shared code (family sieve, H^1(G_S,V) classes, F, fit, P_DQ); proof script imports it.
- Theory for q: at q, L x Q_q = Q_q x Q_q2; H^1_ur(Q_q,V) is 1-dim; local image 1-dim.

## 17:58 UTC fit derivation status
- inert_256_fit.py (laws/) derives F, els; P at chi=1 matches stored at d=11,43,67 (pivot sol), needs sorted S for F(S,2) (S order matters for basis -> els; sorted((2,d,q)) reproduces w7 els exactly).
- Stored field is NOT canonical: beta defined mod kernel of symbol map (dim 3-4 incl. images of H^1(G_S,V)); 4 chi x 2^k candidates, all have N_{F/L}(alpha) in Sel\{xi1}; stored is not min conductor (d=11: 1936 exists vs stored 3455881; d=163: 1024 vs 27206656). Need a deterministic rule; investigating at d=19 (chi=1 pivot != stored, chi=-1 pivot = stored) and 163.
- d=163: xi_1 must be class #0 = point class at m_0=98935 (first points only give class #1 at m=20); scan family to 3e5.
- spawn Pool needs __main__ guard in every driver script (lost time twice).

## 17:58 UTC fit script works at d=11
- Root cause of the non-reproducible beta: bnfinit randomization (fu etc.), so pivot solution differs by run. Fix: enumerate the whole solution coset (2^k, k=3-4), group by polredabs field, pick the field isomorphic to stored P (unique), assert; chi in {+-1,+-2} gives the same coset (chi in F(S,2) has square norm), checked; all candidate fields give same pattern at cell primes (cell primes <=300). So P_{d,q} is NOT canonical: 4-8 fields per pair all satisfy the law; stored one is not min conductor (d=11: 1936 exists vs 3455881; d=163: 1024 vs 27206656).
- Bug fixed: family() forgot d | n.
- Control: random rhs inconsistent 20/20; P+1 fails law at 556/1117 twists.
- Running all 5 pairs -> work/fit_run1.txt

## 18:03 UTC both scripts run
- fit script passes at all 5 pairs (work/fit_run1.txt: law 0 failures at 617-1582 twists to 3e5; control P+1 fails ~50%; random rhs inconsistent 20/20).
- proof script: written, passes at (11,13) X=60000. Fixes: inertness via idealprimedec (not factormod of Lpol, which fails at p|3 index), nffactor needs F in variable w (priority). Started full run -> work/proof_run1.txt (X=500000).
- Selmer group at (11,13): indices [1,2,3] in all 8 classes; Sel NOT inside L({2,d},2) (1 of 3 classes there) => 255's S={2,d} does not carry over; control.
- TODO: proof_256.md; which-q scan (needs own script, maybe laws/ not allowed -> do in work/ and report), extra q per d via fit+proof pairs arg; results files; REPORT.

## 18:12 UTC which-q results (scripts work/whichq*.py, outputs whichq1.txt whichq2.txt)
- Local-image Selmer dims over the 8 classes for all inert odd q<=100, q!=d (62 pairs): ALWAYS constant, same group in all 8 classes; dim 0 or 2 (never 1 or 4). ellrank C=r2+s on 32 twists per pair agrees at all 62 (C=2 const or C=0 const).
- Qualifying q: d=11: 13,19,29,41,61,73 | d=19: 13,31,53,67,79,89,97 | d=43: 19,37,71 | d=67: 11,41,79,97 | d=163: 5,11,23,67,79,89.
- RULE (0 mismatches of 62): q qualifies iff the Mordell-Weil generator P_E of E(Q) (rank 1) lies in 2E(F_q), i.e. ((q+1)/2) P_E = O mod q. Equivalent: xi_E=Kummer class of P_E (the unique class of L({2,d},2)_{N=sq} in W_2 cap W_d^+) is a square at the degree-1 prime of L over q. Mechanism: q-family Sel cap unramified-at-q = {0,xi_E} when phi_q(xi_E)=0; parity makes dim 2. 'only if' is data.
- Also: (cell Sel at d=11,19,67 is NOT small=H^1(G_{2,d},V): W_2 cap W_d^- is empty there) -> don't claim cell Selmer there.
- kappa = [s=2] at n=1 twist (m=q or 4q): d=163 has rank 2 there (t=0 => kappa 0), others rank 0 s=2.
- Plan: move local_image/eight_classes/inert_in_l into fit module, add --which, run extras (2 more q per d: 11:19,29; 19:31,53; 43:37,71; 67:41,79; 163:11,23), proof for P from fit when no stored.

## 18:15 UTC refactor done
- fit module now holds local_image/eight_classes/inert_in_l/field_for/which_q (--which), proof imports; proof uses field_for for pairs without stored P (extras). which q run: 62/62 rule matches (work/which_run1.txt).
- extra (d,q): kappa NOT always 0 at 163/1 else: (11,19) kappa=0. kappa = [s=2] at the n=1 twist (m=q or 4q): kappa=1 iff Sha[2]=(Z/2)^2 there (rank 0), kappa=0 iff that twist has rank 2.
- Running proof X=2e6 main five -> work/proof_run2.txt. Next: extras run, lint, results files, proof_256.md, REPORT.

## 18:13 UTC proof_run2 (X=2e6) in progress; drafted work/proof_256.md (placeholders BASE_TABLE, CHECK_TABLE to fill from runs).
- Lint todo: E501 in docstrings/prints, E731 lambda in spanning_primes, unused vars (cell in law, bad in alpha_step).
- Extras to run after: 11:19 11:29 19:31 19:53 43:37 43:71 67:41 67:79 163:11 163:23 (proof script handles via field_for).

## 18:16 UTC lint clean (E,F,W, 120). Final runs started: work/run_final.sh -> results/inert_256_fit.txt (5 + 10 extra pairs + --which), results/inert_256_proof_main.txt (X=2e6), results/inert_256_proof_extra.txt (X=1e6); to be concatenated into results/inert_256_proof.txt.

## 18:20 UTC final run in progress (fit done -> proof main X=2e6 -> proof extra X=1e6). Earlier X=2e6 run of the same code (before lint edits): all 5 passed: twists 6597/6096/3619/5494/9507 (total 31313), 2-Selmer rank 2 at all, law holds at all.
- Findings log: 4 rows added to ~/.claude/findings/log.csv.
- Left: fill BASE_TABLE/CHECK_TABLE in work/proof_256.md; assemble results/inert_256_proof.txt (main+extra, partials moved to work/); REPORT.md at ~/out8; verify mutation controls (optional).

## 18:25 UTC bug found in extras: (11,29) failed 'all candidate fields give same pattern at first 300 cell primes' because the fit data (m<=60000, p<=517 for 4qp) had lower symbol rank than the full cell. Fix: derive() now computes symbols for all prime n with m<=scan; field_for doubles `fit` until rank(A_fit)==rank(A_scan), and asserts the whole system consistent. Edited atomically while main proof run in progress (only workers import it).
- TODO after run_final finishes: rerun fit part (5+10 pairs + --which) to regenerate results/inert_256_fit.txt, and rerun proof extras (they ran with new code? check).

## 18:18 UTC waiting on run_final (proof main -> proof extra). After: rerun fit part with fixed field_for; assemble results; fill docs; REPORT.

## 18:30 UTC fixed (11,29): candidate fields differ at p=3,23 only because those primes divide the index of the other candidates' polynomials (factormod of a polynomial is not the splitting then); comparison now skips primes dividing the discriminants; pick = least conductor among candidates with no inert index prime. Rerunning run_final.sh (fit 15 pairs + which; proof main X=2e6; proof extras X=1e6).

## 18:35 UTC restarted run_final.sh again (threshold fix ntot>200*len(cand); (19,53) has 245 squarefree primes per candidate of 300). NB: pkill -f on a script name kills the invoking shell (logged).

## 18:50 UTC final run relaunched after more fixes in the fit: (a) rows for BOTH primes of F over p (the two symbols differ for kernel elements whose norm class is not Selmer), (b) extend(): add primes whose twist data raise the symbol rank to its rank at all cell primes <= 20000 (greedy, few ellranks), (c) P chosen among candidates that satisfy the law at all twists and have no inert index prime, (d) comparison of splittings via nfinit+idealprimedec (factormod is wrong at index primes). The cell has only 245 primes below scan/q at (19,53), so '300' became len(first).

## 18:55 UTC all runs done. results/inert_256_fit.txt (15 pairs + which), results/inert_256_proof.txt (5 pairs X=2e6, 10 pairs X=1e6). Mutations: KAPPA[11]=0 -> assert in base_step; P_{19,13} as P_{11,13} -> assert len(inside)==1 in alpha_step. proof_256.md filled. Writing ~/out8/REPORT.md.

## 18:50 UTC DONE. ~/out8/REPORT.md written (60 lines). Deliverables: laws/inert_256_fit.py, laws/inert_256_proof.py, results/inert_256_fit.txt, results/inert_256_proof.txt, work/proof_256.md. Extra verification: work/xiE.py shows the Kummer class of the generator of E(Q) is the cell Selmer class that survives at q (all 5 d); ellrank vs local-image dims agree at all 62 (d,q).
