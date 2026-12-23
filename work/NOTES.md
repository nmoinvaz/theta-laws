# NOTES (task 47)

## 17:10 UTC start
Read docs, both proof pages, InertBaseSum, InertBaseEven (head). Plan of files under lean/ThetaLaws/Ternary/:
- InertKappaFormula.lean  item 1 (Theorem 1, Prop 2 formula core): FHyp structure, uses corollary4
- InertKappaPlane.lean    item 2 (orth of isotropic vector in plane, zeta = 1)
- InertKappaZd.lean       Lemma 1, Theorem 3 (valuation argument, Z_d, pi at 43/163)
- InertKappa19.lean       Theorem 4 (eta_0, b(g))
- InertKappaCases.lean    Prop 2, Theorem 5 case split; Lemma 6 if time
Each: structure of named hypotheses, model, mutants, #print axioms.
Check with ~/leancheck.sh from ~/w47/lean only.

## 17:11 UTC
InertKappaFormula.lean DONE: checks, 0 warnings, 538 MB peak (~1 min). Contains C4/C4.concl (corollary4), KDat/KHyp, core,
theorem1 (+_adm,_zero,_gu), fit_of_adm, prop2 (needs only zeta in {0,xiE}, chi xiE=0), model/model2, 5 mutants.
Defines AGrp Bool & product instances (do not import InertBaseQ together with it). f2 macro = xor cancel/sort.
Next: InertKappaPlane.lean (item 2).
