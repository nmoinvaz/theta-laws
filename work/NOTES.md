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
- (time not recorded; real clock was within 13:30-13:48 UTC): Legendre.lean (Euler, mul, period, (-1/p)), ListSum.lean, Gauss.lean (Gauss lemma + Eisenstein
  parity), Lattice.lean (lattice count) all check, no sorry. Next: Reciprocity.lean ((2/p), (p/q)), then
  JacobiModel.lean.
- (time not recorded; real clock was within 13:30-13:48 UTC): Reciprocity.lean (leg_two, leg_recip) and JacobiModel.lean (jac, Jacobi.model) check with no sorry.
  Remaining: decide examples, use files per folder (step 4), docs/lean.md, stretch (step 5), REPORT.
- (time not recorded; real clock was within 13:30-13:48 UTC): JacobiModel.lean checks (decide examples pass, axioms propext/Classical.choice/Quot.sound). Wrote use files
  (not yet checked): Congruent/JacobiLaws, Sqrt2/JacobiLaws, Sqrt7/JacobiLaws, ClassOne/JacobiLaws, AtkinLehnerJacobi,
  Ternary/JacobiLaws (JacobiReciprocity, SecondSupplement, EulerCriterion). Building Congruent Law2/3/16/8/1112 first
  (log: work/build_congruent.log). Then Sqrt2 chain, AtkinLehner, Ternary.Biquadratic. Then stretch, docs, REPORT.
- (time not recorded; real clock was within 13:30-13:48 UTC): Law2/3/16/8/1112 built (Law8 peak 4237 MB, close to cap). Congruent/JacobiLaws.lean checks (defs, since a
  theorem needs an explicit type; linter.defProp off). Chain build of Sqrt2/Sqrt7/ClassOne/AtkinLehner/Biquadratic/Symbols
  running, log work/build2.log. Drafted Congruent/SymbolModels.lean (GSym.model), unchecked.
- (time not recorded; real clock was within 13:30-13:48 UTC): all use files check: Congruent/Sqrt2/Sqrt7/ClassOne JacobiLaws, AtkinLehnerJacobi, Ternary/JacobiLaws.
  SymbolModels.lean (GSym.model) checks (525 MB). Next: build Law3Sym, TwistPhase (build3.log); add GSym-based
  instantiations (law3_odd_symbol, law3_even_f, twist_f, twist_sign, cross_sym) to SymbolModels; add imports to
  ThetaLaws.lean; docs/lean.md bullets + section; axioms check; REPORT.
- (time not recorded; real clock was within 13:30-13:48 UTC): GSym instantiations added to SymbolModels.lean (law3_odd_symbol_model, law3_even_f_model, twist_f_model,
  twist_sign_model, cross_sym_model); all use files build (build4.log). ThetaLaws.lean imports, Congruent.lean docstring,
  docs/lean.md bullets edited. Remaining: docs section (work/docs_section.md draft), WSym model (optional), REPORT.

- 13:48 UTC (date -u): all files above check; axioms of model and instantiations are propext, Classical.choice, Quot.sound only.
