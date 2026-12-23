# NOTES (task 39: Jacobi model)

## Plan
1. Congruent/Legendre.lean: leg by Euler's criterion; Euler, mul, period, (-1/p).
2. Congruent/Gauss.lean: Gauss's lemma (+ Eisenstein parity), by product/sum over perm of 1..h.
3. Congruent/Lattice.lean: lattice count. Congruent/Reciprocity.lean: (2/p), (p/q).
4. Congruent/JacobiModel.lean: jac via minFac recursion with fuel; Jacobi.model.
5. Use files per folder; docs/lean.md edits.

## Log
- 2026-12-23 13:30 UTC: read docs and Jacobi.lean, Prime.lean. Design: leg a p = Euler's criterion value,
  uniqueness lemma (value in {-1,0,1} congruent to a^h mod p), induction principle on odd n via minFac.
- 13:38 UTC: Legendre.lean (Euler, mul, period, (-1/p)), ListSum.lean, Gauss.lean (Gauss lemma + Eisenstein
  parity), Lattice.lean (lattice count) all check, no sorry. Next: Reciprocity.lean ((2/p), (p/q)), then
  JacobiModel.lean.
- 13:50 UTC: Reciprocity.lean (leg_two, leg_recip) and JacobiModel.lean (jac, Jacobi.model) check with no sorry.
  Remaining: decide examples, use files per folder (step 4), docs/lean.md, stretch (step 5), REPORT.
