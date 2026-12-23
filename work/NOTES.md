# NOTES
Wed Dec 23 12:23:59 AM UTC 2026 start task 17
Wed Dec 23 12:24:10 AM UTC 2026 read 254/257/258 pages, draft 261, REPORT14. Next: read script, download refs (MR, Kramer?, BF) to ~/dl/
Wed Dec 23 12:24:51 AM UTC 2026 downloaded MR, BF to ~/dl/mr17 ~/dl/bf17 (text via pypdf). Kramer: checking source
Wed Dec 23 12:25:07 AM UTC 2026 Kramer paper unavailable (ams.org 403; no workaround). Cite via MR Thm 2.7 only. MR bibliography: Kramer = Trans AMS 264 (1981) 121-135, not Compositio.
Wed Dec 23 12:29:59 AM UTC 2026 Read all of draft+script. Verified vs text: MR Lemma 2.9-2.11, 3.2, Prop 3.3, Thm 2.7; PR Prop 4.10, Thm 4.13(a), Prop 2.6(c); BT Thm 1.1 (any prime p, CM E/Q). Findings so far: logic of Steps 1-9 holds; draft slip: Step 2 says |W|=8 but Statement/258 say 3 nonzero classes (check numerically); notation clashes (M matrix vs Galois closure, N, S). Kramer not obtained (403), cite via MR.
Wed Dec 23 12:31:03 AM UTC 2026 Verified BF Thm 1.1/Cor 2 (E/Q CM with L!=0: L/Omega = #Sha/#E(Q)^2 prod |Phi_v|). PLAN: A referee experiments (work/ref_checks.py: |W|, Sel(E_0)=A_s via ellrank, dim S^T, (R), C(y,y)=0 all y); review_261.md; B restructure inert_261.py steps+mutants (arith,base,local,compare,recip,law,sign,bsd); C proofs/inert-261.md; D BSD corollary; REPORT in ~/out17.
Wed Dec 23 12:31:51 AM UTC 2026 ref_checks.py started d=11,19,43,67 Q=100 -> work/out/ref_*.txt (T2: Sel(E_0)=A_s; T3-5; T6 D=eps m both signs). d=163 after.
Wed Dec 23 12:35:17 AM UTC 2026 ref_checks.py passed at all 5 d (T1 |W|=4 not 8; T2 Sel(E_0)=A_s at ~100 twists/d; T3 dim S^T=a-v+k ~250 sets/d; R at 5000 pairs/d; C(y,y)=0 on all y in N; T6 D=eps m both signs w/ s=eps(-1)^k). Logic of draft Steps 1-9 holds; fixes = |W|=4, notation, unify D=eps m (s=eps(-1)^k) in thm, H^1(Q_p1,V)=0, explicit RREF circuit argument. Next: mutants experiment then restructure script.
Wed Dec 23 12:39:56 AM UTC 2026 script restructured: steps arith base local compare recip law sign bsd stats stretch; arith/base/local/compare/recip OK at d=11; fixing sign; then bsd; then rerun all & write results. NOTE finding: (R) invariant under u->u+c*lambda so m_q cannot be its control; m_q control is end-to-end (local step vs ellrank k<=2).
Wed Dec 23 12:42:58 AM UTC 2026 script lint clean; steps all run at d=11 (arith base local compare recip sign bsd). Next: full runs -> results/inert_261.txt (work/run_all.sh), then review_261.md, proofs/inert-261.md, REPORT.
Wed Dec 23 12:43:16 AM UTC 2026 launched work/run_all.sh (all steps -> work/out/results_new.txt, progress in work/out/progress.txt); ~60 min
Wed Dec 23 12:44:45 AM UTC 2026 review_261.md written (verdicts: all hold; fixes: |W|=4, D=eps m unify, H1(Q_p1,V)=0, alternating pairing, circuit RREF). Runs in progress.
Wed Dec 23 12:47:06 AM UTC 2026 proofs/inert-261.md draft written with placeholders <<...>> to fill from results_new.txt (make_tables)
Wed Dec 23 12:48:55 AM UTC 2026 page drafted; run_all in progress (bsd step), sign rerun needed after (code fixed)
Wed Dec 23 12:50:24 AM UTC 2026 waiting for law runs; fill_page.py + make_tables.py ready in work/; sign steps must be rerun after run_all (old failed blocks in results_new)
Wed Dec 23 01:20:01 AM UTC 2026 law runs 1,2 done identical to task-14 results; others pending
