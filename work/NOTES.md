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

## 17:25 UTC
InertKappaPlane.lean DONE (Plane.orth/third, ZDat/ZHyp, loc_in_line, zeta_one, model, mutants dot/norm/fin); 0 warnings, 496 MB.
(Classical.choice appears in axioms of orth: by_cases.) Next: InertKappaZd.lean (Lemma 1, Thm 3 Z-part): use N : A -> Qc hom for "norm square".
Model at d=43 with B5 masks: sgn=a0, N=(a0,a1+a2,a3+a4), va=a1, vb=a1+a0, Z={0,6,24,30}, Zev={0,24}, xiE=24.

## 17:40 UTC (approx, see date)
InertKappaZd.lean DONE: ZdDat/ZdHyp (A = L(S_q,2) with vq; Z_d = {vq=0,sgn=0,N=0}; par: N a = 0 -> va=vb), lemma1_Z/v/ev/pi,
thm3_even/odd/notadm/g2(_cases), model d=43 (A6 = B5 x Bool), 4 mutants. 0 warnings, 1.8 GB peak (set_option synthInstance.maxSize 1024).
Next: InertKappa19.lean (Theorem 4) with D19Dat linking ZdDat and KDat; then InertKappaCases (Thm 5, Prop 2 via Formula, Thm 2 fit, Lemma 6).

## 17:50 UTC (see date)
InertKappa19.lean DONE (thm4_1/2/3, D19Dat/D19Hyp, model on X3=B3xBool^2, 4 mutants), 0 warnings. Zd file split: ZdHyp (base) + ZdPi (pi, eps, g2).
Next: InertKappaCases.lean: Branch inductive (two/nineteen/split) + theorem5 case split; then InertKappaSix.lean (Lemma 6); then docs (lean-ternary-2 rows, ThetaLaws.lean imports, ## Lean section), REPORT.

## 17:40 UTC (date -u says 17:3x)
InertKappaCases.lean DONE (Fit5, two_fit, fit5_of_zeta, split_fit, nineteen_fit, Row/Kind/Prem, theorem5, models modelTwo/Nineteen/Split, mutants) 0 warnings 530 MB.
InertKappaSix.lean DONE (Lemma 6 via ssum reciprocity; model, 3 mutants) 0 warnings.
All 7 files compile individually. TODO: fix docstrings (Formula: 'all terms nonzero' wrong; remove prop2 mutant claim; Zd: vq/ZdPi), add imports to ThetaLaws.lean,
docs/lean-ternary-2.md rows, ## Lean in proofs/inert-kappa-3.md (<=60 math), final timing run of every file, REPORT in ~/out47/REPORT.md.

## 17:40 UTC
ThetaLaws.lean imports added (6). docs/lean-ternary-2.md: 6 rows added. Final timings: Formula 6s/539MB, Plane 2s/499MB, Zd 44s/1799MB, 19 9s/829MB, Cases 3s/531MB, Six 1s/<1MB (0 warnings).
TODO: ## Lean section in proofs/inert-kappa-3.md (<=60 math exprs), REPORT.md, final review of docstrings; maybe strengthen.

## 17:45 UTC
REPORT written to ~/out47/REPORT.md. ## Lean section added to proofs/inert-kappa-3.md (24 math). All six files re-checked with the per-theorem #print axioms lines: 0 warnings, no sorryAx/ofReduceBool.
Remaining: final sanity pass.
