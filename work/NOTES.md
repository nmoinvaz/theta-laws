# NOTES task 36
- 2026-12-23T11:04:46Z started; read docs/lean.md, lean-ternary.md, inert-191.md.
- 2026-12-23T11:09:51Z plan item 1: lean/ThetaLaws/Ternary/Inert191.lean (Rat, IsPrime own def, Leg d symbol structure, Mset, Rec, rec_unique over class sets P, Hyp structure, sign step via t=1 trick, assembly, model g=1_M with eps=-l[l^2|m], no-link model a_3!=a_7, mutants). Items 2: lean/ThetaLaws/Ternary/ThetaRatios.lean ; 3: lean/ThetaLaws/AtkinLehnerPair.lean.
- 2026-12-23T11:12:16Z Inert191.lean: Part A (rec_unique), sign step, Hyp, law191_class, law191_W1, s_eq_of_W1 compile (514 MB). Next: model d=11 (g=1_M, eps=-l[l^2|m]), no_link, mutants.
- 2026-12-23T11:14:10Z Inert191.lean DONE: checks in ~3 s, peak 584 MB, axioms propext/Classical.choice/Quot.sound, no sorry. Added import to ThetaLaws.lean. Still to do for item 1: docs rows (lean-ternary.md), Lean section in proofs/inert-191.md. Next item 2 (ThetaRatios.lean).
- 2026-12-23T11:20:18Z item 2 design: ThetaRatios.lean in Ternary/: Cx pairs over ordered field (Lean.Grind), hp/negconj/fr/act, Theta hyp structure (forall z in H), class data (CGrp, cls, gkz), general (248) pair theorem; h=1 realness = instance X=Y=1 of it. Pointwise numeric model + zero model; mutants.
- 2026-12-23T11:22:19Z ThetaRatios.lean: Cx basics + hp/negconj/fr/act + fr_hp compile; next: im_act, structures Theta/Classes, pair248, real_ratio, models
