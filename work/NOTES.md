# NOTES for task 50
Wed Dec 23 06:48:11 PM UTC 2026 start. Read docs. Plan: item1 Inert255 split, item2 Models/RootInert, item3 sq file, item4 docstrings.
Wed Dec 23 06:50:18 PM UTC 2026 Inert255Def built; Cup block 12 g: 1869MB 16s. generator work/gen255.py (blocks as j<N, lo+j since no decidableLoHi in core). testing 16-blocks cup, 24 grp
Wed Dec 23 06:50:46 PM UTC 2026 Inert255.lean rewritten (assembly from Grp0/1, Cup0-5); block runs in work/run255.log. Grp0/1 912MB 5-6s
Wed Dec 23 06:51:27 PM UTC 2026 RootInertDef.lean drafted (RootInert lines 16..F163); tail saved work/rootinert_tail.txt. Cup0 2286MB 20s, Cup1 2291MB 19s. Next: RootInert check files, Models split (homRange into 64-blocks), then item 3,4, docs
Wed Dec 23 06:55:18 PM UTC 2026 Inert255 split DONE: Def, Grp0/1 (912MB,6s), Cup0-5 (2290MB, ~21s each), Inert255 check 517MB 2s. Models split drafted (ModelsDef, ModelsPari, ModelsHom0 test), RootInertDef drafted
Wed Dec 23 06:58:13 PM UTC 2026 Inert256 builds+checks (525/564MB, 2-4s). ModelsDef built; Hom 64-blocks (16 files, 1.9GB/15s each; 128-block 3.2GB) running -> work/runhom.log; ModelsPari 0MB 1s
Wed Dec 23 06:59:05 PM UTC 2026 wrote Models.lean/RootInert.lean rewritten, RootInertDef/C*/Data, Inert256Square.lean. Hom loop running (runhom.log)
Wed Dec 23 07:02:47 PM UTC 2026 Hom0-15 all pass (~1.9-2.1GB, 16s each). item4 docstrings edited. next: build Models, RootInert C*
Wed Dec 23 07:06:50 PM UTC 2026 RootInert split done: Def, C11..C163 (~840MB 4s), D11..D163 (1370MB 8s), Data (join), Model 2802MB 26s, Ctl 2466MB 21s; Models checks 505MB 3s; RootInert check ok. Next: SignsInert, Axioms, Models build, docs, report
Wed Dec 23 07:09:28 PM UTC 2026 docs edited (lean-2, lean-ternary, lean-ternary-2). Remaining: verify warnings on all new files, final check, REPORT
Wed Dec 23 07:22:42 PM UTC 2026 DONE: report written ~/out50/REPORT.md
