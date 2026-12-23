# NOTES
Wed Dec 23 12:23:59 AM UTC 2026 start task 17
Wed Dec 23 12:24:10 AM UTC 2026 read 254/257/258 pages, draft 261, REPORT14. Next: read script, download refs (MR, Kramer?, BF) to ~/dl/
Wed Dec 23 12:24:51 AM UTC 2026 downloaded MR, BF to ~/dl/mr17 ~/dl/bf17 (text via pypdf). Kramer: checking source
Wed Dec 23 12:25:07 AM UTC 2026 Kramer paper unavailable (ams.org 403; no workaround). Cite via MR Thm 2.7 only. MR bibliography: Kramer = Trans AMS 264 (1981) 121-135, not Compositio.
Wed Dec 23 12:29:59 AM UTC 2026 Read all of draft+script. Verified vs text: MR Lemma 2.9-2.11, 3.2, Prop 3.3, Thm 2.7; PR Prop 4.10, Thm 4.13(a), Prop 2.6(c); BT Thm 1.1 (any prime p, CM E/Q). Findings so far: logic of Steps 1-9 holds; draft slip: Step 2 says |W|=8 but Statement/258 say 3 nonzero classes (check numerically); notation clashes (M matrix vs Galois closure, N, S). Kramer not obtained (403), cite via MR.
Wed Dec 23 12:31:03 AM UTC 2026 Verified BF Thm 1.1/Cor 2 (E/Q CM with L!=0: L/Omega = #Sha/#E(Q)^2 prod |Phi_v|). PLAN: A referee experiments (work/ref_checks.py: |W|, Sel(E_0)=A_s via ellrank, dim S^T, (R), C(y,y)=0 all y); review_261.md; B restructure inert_261.py steps+mutants (arith,base,local,compare,recip,law,sign,bsd); C proofs/inert-261.md; D BSD corollary; REPORT in ~/out17.
Wed Dec 23 12:31:51 AM UTC 2026 ref_checks.py started d=11,19,43,67 Q=100 -> work/out/ref_*.txt (T2: Sel(E_0)=A_s; T3-5; T6 D=eps m both signs). d=163 after.
