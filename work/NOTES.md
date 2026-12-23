# Notes for task 38

- 12:37 UTC start. Read docs/lean.md (first 80 lines), lean-ternary.md, lean-ternary-2.md. Order: (11)/(12), (13)-(15), (174)/(175), Lattice214.
- 12:55 read pages for (11)/(12) [congruent-hexagonal.md "Laws (5),(6),(11),(12)", hex_chain_check.py], (13)-(15) [cubic.md 162-246], (174)/(175) [sqrt-2-congruences.md 103-128]. No existing Lean for (5),(6) theta side, none for (13)-(15). Reuse: Eta27.DiffRing, Sqrt2/Law172, Law168. Lean uses Lean.Grind.CommRing + grind.
- Plan: files Congruent/Law1112.lean, Eta27Cubic? (new names): Cubic/Law1315.lean, Sqrt2/Law174.lean, Sqrt2/Law175.lean, Ternary/Lattice214Model.lean.
- (real clock: 12:3x UTC at start; entry above stamped 12:55 is wrong.) Findings so far:
  * Fin n is a CommRing, not a Field, in core: use explicit inverses (half, third) in models.
  * Item 4 plan: Huni provable for ALL Q (take y = adj(M) v / p, x_j = (u_j - A v_j)/p with pi1 = A + w); hprime provable for every prime p, any c0, via residue map O -> Z/p (no class number needed).
  * Item 1 plan: chain hypothesis = the script hex_arith_check C_p identity; Lean derives (11),(12) page forms from Euler/Fermat/Wilson hyps. Model in Fin 13 (n=1): iota=beta=5, omega=3, sigma=4, T=1, M=12.
  * proofs/katz/hex_arith_check.py reproduced as work/py/hexchk.py (no numpy here).
- 12:5x UTC: work/lean/L1.lean (draft of lean/ThetaLaws/Congruent/Law1112.lean, the real file currently holds only a docstring draft + misplaced import; rewrite from L1 when done) has Base structure, law11_core, law12_core compiling (peak 507 MB). TODO: page forms (law11_page/law12_page), t_residue + second_supp via Jacobi, model13 (Fin 13) + mutants, then (13)-(15).
- 12:54 UTC: ITEM 1 DONE: lean/ThetaLaws/Congruent/Law1112.lean (checks, ~4 s, peak ~570 MB; axioms propext/Classical.choice/Quot.sound). Contains Base, law11_core/page, law12_core/page, t_residue (Jacobi), models at p=13, 73 (iota=beta and -beta), 5 mutants. TODO later: docs row in docs/lean.md, bullet in proofs/congruent-hexagonal.md, import in ThetaLaws.lean.
- 12:58 UTC: (15) done in work/lean/C1.lean (Hyp15, cube_eq, xi_cube, law15, models p=19,73, 5 mutants), will become lean/ThetaLaws/Cubic1315.lean with (13),(14). Design for (14): ring K with involution cj + no-zero-divisor hyp; model K=F_11[s]/(s^2+3) (pairs of Fin 11). (13): nine_sq + Coates-Wiles assembly.
- 13:04 UTC: ITEM 2 DONE: lean/ThetaLaws/Cubic1315.lean (imports ThetaLaws.Eisenstein; check ~10 s?, peak 1032 MB). (13) Hyp13/law13 + models p=19,73; (14) Hyp14 (ring with conj, F121 model) + J_eq; (15) Hyp15/law15 + models p=19,73 + mutants. Next: item 3 ((174),(175)) reuse Sqrt2/Law172, Law168; then item 4 (Lattice214: Huni general proof; hprime via residue map); then docs, ThetaLaws.lean imports, report.
