# Notes (task 24)

- 05:31Z read pages and Lean files. No oleans are built, so `import ThetaLaws.Ternary.Inert259B` fails under leancheck.
  Plan: new files import only core and a small shared base `F2Sum.lean`; the 259B instance file is checked as a
  textual concatenation (259B body + new bodies) in work/.
- Plan: (1) Inert262Affine (Fin (k+2) -> Bool, xsum), (2) Inert262Lemma2 (k=3 by decide, general k if time),
  (3) Inert261Gen (bordered matrix, Vec n = Fin n -> Bool, csum counting, row space = N-perp by induction on a).
- 05:40Z F2Sum.lean (base) and Inert262Affine.lean (k general: affine4B, affine, shift_rel, three_base, three_matrices,
  three_base_C, 4 mutants) check via work/chk.sh (concat, no oleans). Next: Inert262Inst259 (k=2 instance), then Lemma 2, then 261 general.
- 05:50Z Inert262Inst259.lean checks (concat of 259B+F2Sum+Affine+Inst): peak 619 MB. Part 1 done except cleanups
  (unused simp args), docs. Next: Inert262Lemma2.lean.
