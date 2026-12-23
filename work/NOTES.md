# NOTES (task 49)
- 18:0x UTC start. Read docs. (256) row of lean-ternary.md cites "Euler's criterion that symbol 1 is a square".
- Plan item 1: new file lean/ThetaLaws/Congruent/EulerConverse.lean: Lagrange bound (list polys, synthetic division `quo`), then
  euler converse for Congruences.IsPrime. Inert256.lean can't be imported (needs Inert255); `twist_q` there ends in `euler q (n n0) = 1`.
  Standalone Nat statement `a^((q-1)/2)%q=1 -> ∃x, x*x%q = a%q` will be what the (256) row cites.
- Item 2/3 not started.
- 18:05 UTC item 1 DONE: Congruent/EulerConverse.lean (2 s, 514 MB) and Ternary/Inert256Sq.lean, both 0 warnings. TODO: docs rows + add imports to ThetaLaws.lean.
- 18:12 UTC item 2: Quartic.lean peaks ~5GB. Measured: quartic_m0 alone 2.2GB (20 s), control ctl x m chunk 2.0GB, 2 chunks in one file 2.2GB
  (memory does not add across theorems). Plan: QuarticDef.lean (defs, lines 1-204 of Quartic.lean, built OK 492MB), QuarticM01/M23/Ctl1/Ctl2
  files, Quartic.lean imports them. Counts [ctl1: 384,256,384,256], [ctl2: 96,256,160,128].
