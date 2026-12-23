# NOTES task 41
- 2026-12-23T13:55:36Z started; read docs/lean.md (Jacobi section). Next: inventory.
- 2026-12-23T13:57:34Z read Law1112 (Base fields: fer2, eu3, ht6, be_sq(Wilson), hE12, hE3), Prime, Legendre, Biquadratic (BQR general statement over ZI). Plan: new files Congruent/Law1112Classical.lean (Wilson+Base'), Congruent/QSymModel.lean, then bqr special case lambda=-3 via Jacobi/Gauss sums (g^4=pJ^2, Frobenius mod 3). 
- 2026-12-23T13:59:57Z DONE Congruences/Wilson.lean (wilson, wilson_half; checks, axioms clean). Next: Congruent/Law1112Classical.lean, Congruences/Classical hexagon euler2/3, QSymModel.
- 2026-12-23T14:04:33Z DONE Congruent/Law1112Classical.lean (BaseC, toBase, law11/12_classical, models 13/73 both iota; all axioms clean). Next: QSymModel (item 3). Later: edit Law1112.lean docstring last para; docs.
- 2026-12-23T14:08:53Z DONE Congruent/QSymModel.lean (QSym.model, chi_zero_iff, chi_euler, Law34 thms at model; values). Next: HexagonalClassical (euler2/euler3 hyps of Hexagonal.lean), inventory, then item 4.
- 2026-12-23T14:10:11Z DONE Congruences/HexagonalClassical.lean (euler2, euler3, wilson_root, law46_classical). Next: inventory scan (Law16 heuler, PropQ, QuarticLinesM, Octic, Cubic1315), then item 4.
- 2026-12-23T14:11:54Z Item 4 analysis: only quartic_neg3 uses bqr (lam=-3, pi prime norm p=1 mod 12). Plan: cheap deliverables first (Law16Classical, OcticClassical, inventory, docs, report), then Gauss-sum proof of special case (g^3=chi(3)g', g g'=chi(-1)p, g^4=pJ^2, J=+-pi). Wilson/ModP etc done.
