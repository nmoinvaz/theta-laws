# Task 52 notes
- 19:34 UTC start. Read docs, Twist.lean (4 checkTwAll p=7,13,19,73 at M<=200, constant, control).
- 19:39 Composite19Def, Composite19P{p}{A,B,C}, Composite19Const written, Composite19.lean rewritten (not yet built). TwistP7A ok 2457MB 19s
- 19:41 queued Composite19 build after Twist (work/c19.log). Hex182Def.lean, PowersDef.lean written (unbuilt)
- 19:42 Twist split built: TwistP{7,13,19,73}{A,B,C} 18-21s peak 2457-2470MB each; TwistConst peak 2764MB (to re-measure alone), TwistP7C peak not sampled (re-measure by file). Twist.lean had unused simp args, fixed (re-build pending, also Composite19.lean). c19 build running -> work/c19.log
- Probe: one line of checkTw at M<=200 = 1.25GB 9s; 3 lines = 2.46GB; kernel cache grows per theorem, so group <=3 lines per file.
- Drafts ready: Hex182Def.lean, Fermat183Def.lean, PowersDef.lean (no imports); probes work/HexP*.lean FerP*.lean PowP*.lean
