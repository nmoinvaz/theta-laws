# Task 52 notes
- 19:34 UTC start. Read docs, Twist.lean (4 checkTwAll p=7,13,19,73 at M<=200, constant, control).
- 19:39 Composite19Def, Composite19P{p}{A,B,C}, Composite19Const written, Composite19.lean rewritten (not yet built). TwistP7A ok 2457MB 19s
- 19:41 queued Composite19 build after Twist (work/c19.log). Hex182Def.lean, PowersDef.lean written (unbuilt)
- 19:42 Twist split built: TwistP{7,13,19,73}{A,B,C} 18-21s peak 2457-2470MB each; TwistConst peak 2764MB (to re-measure alone), TwistP7C peak not sampled (re-measure by file). Twist.lean had unused simp args, fixed (re-build pending, also Composite19.lean). c19 build running -> work/c19.log
- Probe: one line of checkTw at M<=200 = 1.25GB 9s; 3 lines = 2.46GB; kernel cache grows per theorem, so group <=3 lines per file.
- Drafts ready: Hex182Def.lean, Fermat183Def.lean, PowersDef.lean (no imports); probes work/HexP*.lean FerP*.lean PowP*.lean
- 19:47 Composite19 split built OK: P blocks 2457-2469MB 19s, Const 1625MB 12s, Composite19 557MB, Hex181 2465MB 25s. Next: Hex182 probes
- 19:50 Hex182 split written (Def, Tab, Exp0-3 [50 N each], Van0-5, Mod); building -> work/hex182.log. Probes: table+hecke 773MB, exp 50N@top 2.2GB, van 50N 1.6GB, models 1.9GB
- 19:52 Hex182 built OK (Exp 1.76-2.22GB, Van 0.58-1.59GB, Tab 772MB, Mod 1998MB, Hex182 563MB). Join pattern: rw [List.all_eq_true]; intro N hN; rw [List.mem_range] at hN; by_cases; exact (simp only failed to match)
