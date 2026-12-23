# Task 37 notes

- 2026-12-23 11:42Z start. Read lean.md, lean-ternary.md, quartic-lines.md, QuarticElem.lean.
- 11:5x Plan item 1: file Congruences/QuarticLines.lean (imports GaussHensel only). Model R = F_q x F_q (Fin q pairs, swap = conj), n=5,b=7,f=-4,N=64, q prime = 1 mod 64 w/ 5 QR. Hyps: Lemma A' (S(Mw)=K G phi(-8f) S), S(Mw)=conj S, BEW Gauss sum square, ex additive char (period N, ex(N/4)=I), G(phi)^2 formula (Cor F twist-phases), n^2 nonzerodivisor. Proved: Lemma M' (ints), X phase, K^2, Thm P', Cor F' by (V): PP*TT=pi_p^2*QQ.
- 12:3x QuarticLinesM.lean done+checks (Lemma M' ints, Leg, lemmaM3, inst5, mutants), 550MB. Next: QuarticLines.lean (R assembly, Phase char, K^2, P', Cor F'), model F_q x F_q, q to be searched (5 QR, sqrt of c^2, G^2).
- 12:2x QuarticLines.lean: Phase4, phase_int, K_core_R, K_sq done (no sorry, 531MB). Next in same file: thmP (conj S), PrimeD/corF (V lemma PP*TT=pi^2*QQ), model Cq=Fin 641 pairs (works in /tmp/t3.lean), q=641: zeta w/ zeta^16=iota, 5 QR (s=84), c^2 QR ok, Gp roots ok. Then item 2.
- 12:2x Item 1 Lean DONE: QuarticLinesM.lean, QuarticLines.lean (K_sq, thmP, corF), QuarticLinesModel.lean (R=F641^2, n=5,b=7, S nonzero, mutants). Remaining item 1: docs rows (lean-ternary or lean.md Congruences? -> lean-ternary-2?), quartic-lines.md Lean bullet, ThetaLaws.lean imports. Next: item 2.
