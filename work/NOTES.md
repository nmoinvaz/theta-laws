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
