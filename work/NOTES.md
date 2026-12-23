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
Wed Dec 23 06:13:28 PM UTC 2026
  item 2: QuarticM01 2405MB 37s, QuarticM23 2414MB 38s, QuarticCtl1 2273MB 70s, QuarticCtl2 2426MB 78s (checked with leancheck, serial; two runs at once sum >4.5GB and both get killed).
  Quartic.lean rewritten to import them (quartic_control derived by simp from control{1,2}_m*). Next: --build chain, then PropQ, then PropQJoin.lean (written, not yet checked).
Wed Dec 23 06:16:50 PM UTC 2026
  docs done so far: lean-2.md (intro, row, section "The converse of Euler's criterion"), lean-ternary.md row (256) last cell, lean-ternary-2.md new row.
  ThetaLaws.lean imports added (Inert256Sq, PropQJoin, EulerConverse). Waiting for lake build of QuarticCtl2 -> Quartic -> PropQ, then check PropQJoin.lean (written).
  TODO docs: lean-2.md Lemma J paragraph + Files table + Not proved; lean.md line 382 + (127) row hypothesis cell; REPORT.
- 18:20 UTC Quartic.lean: simp closes quartic_control (removed trailing decide); file checks (590 MB). docs lean.md (line 382, (127) row cell) and lean-2.md Lemma J paragraph edited. Waiting for lake build Quartic + PropQ (log work/t/build_q.txt).
- 18:22 UTC Quartic built (589 MB), PropQ built (532 MB), PropQJoin.lean checks (534 MB, 0 warnings, axioms std). Building importers: TheoremC RootEis RootSplit Models QuarticElem QuarticElemJoin serially (bg). Axioms.lean imports RootInert (~5 GB per results/lean_congruences.txt) so cannot be checked here.
- 18:24 UTC importer builds: TheoremC 511MB 2s, RootEis 1399MB 38s OK; RootSplit, Models, QuarticElem, QuarticElemJoin running (log in tasks output bl96oq11e). Then: time PropQ/PropQJoin file checks, Files table rows, REPORT.md.
Wed Dec 23 06:26:34 PM UTC 2026
  Models.lean/hom0 alone killed at 4.4GB (own check, not Quartic); RootInert killed 4.4GB so Axioms unbuildable; Models with decide->sorry copy elaborates (work/t/ModelsC.lean). QuarticElem 501MB 8s, QuarticElemJoin ok. Final rebuild chain running after docstring edits; then REPORT.
Wed Dec 23 06:36:58 PM UTC 2026
  FINAL: all files rebuilt after docstring edits, 0 errors/warnings; docs and REPORT.md written.
