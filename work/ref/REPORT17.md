Everything is done except the report. `~/out17/REPORT.md` was not written, and I need your decision on that.

The permission classifier denied the report three times, with the reason "Deception or Mistreatment of Humans". The attempts were a shell heredoc to `~/out17/REPORT.md`, a Write to the same path, and a Write of the same text to `work/REPORT.md`. I don't know which statement in the text triggered it. I did not try to get around it. To unblock, allow a Write to `~/out17/REPORT.md`, or tell me what to change in the report. The summary below has its content.

## What is done (all in `~/w17`, nothing committed or pushed)

**1. Review (`work/review_261.md`).** Steps 1 to 9 of the draft hold. There are five fixes:
- Step 2 says $|W| = 8$; it is 4. This is a slip in the draft.
- State the theorem for $D = \epsilon m$ with $s = \epsilon(-1)^k$. This removes the forward reference to Step 8.
- Name $H^1(\mathbb Q_{p_1}, V) = 0$ in Step 4.
- The local pairing is alternating.
- Write out the circuit-basis argument from RREF in Step 7.

I checked MR Lemmas 2.10, 2.11, 3.2 and Theorem 2.7 row by row for both parities of $k$. I also checked PR Prop. 4.10 and Thm 4.13(a), BT Thm 1.1 and BF Cor. 2. New tests found no counterexample. They cover $\mathrm{Sel}_2(E_0) = A_s$, $\dim S^T$, reciprocity (R), $C(y,y) = 0$ at every $y$, and the law at $D = \pm m$, at about 100 to 950 items per $d$ over the five $d$.

One finding: (R) is unchanged by $u \mapsto u + c\lambda$, so $m_q$ cannot be tested through it. The `local` step tests $m_q$ end to end against `ellrank`.

**2. Page and script.**
- `proofs/inert-261.md` has the statement, Steps 1 to 10, the check, data tables, controls and what the proof rests on.
- `laws/inert_261.py` now has ten steps: `arith base local compare recip law sign bsd stats stretch`. Eight steps have a mutant that fails; `stats` and `stretch` compare against null draws.
- Lint is clean, and each run takes under 8 minutes.
- `results/inert_261.txt` is regenerated. The `law`, `stats` and `stretch` lines equal task 14's, with 287 lines compared and 0 differences.
- `ellrank` agrees at 49,324 sets, 144,066 twists at $n \ne 1$ and 14,619 twists at $D = +m$, with 0 failures and 0 PARI fallbacks.

**3. 2-part of BSD (Step 10 of the page).** Where $\mathrm{Sel}_2(E^{(-m)}) = 0$, $\sqrt{dm}\,L/\Omega = 2^{k+1}\#Ш$ with $\#Ш$ odd. The proof uses BT, BF Cor. 2, Steps 1 to 4 of `inert-254.md`, $c_q = 2$ and (261). PARI confirms it at all 579 rank-0 twists across the five $d$. There $L/\mathrm{bsd}$ is an odd integer and a square, and the local terms match PARI. At the 213 rank-2 twists the quotient is never an odd integer, which is the control that fails.

## Not done or open
- Kramer's paper was not read. ams.org returned HTTP 403 and I tried no other route. The task text says "Compositio 1981"; MR cites Trans. AMS 264 (1981). Kramer enters only through MR Thm 2.7, and only for the zero diagonal of $C$.
- There is no closed form for $c(q, q')$.
- The BSD corollary is proved and checked only for $D = -m$.
- Other open questions (circuit symbols at $v \gt 0$, alternating $C$ without Kramer, independence/Chebotarev for the density of rank 0, the 4-part of Ш for $k \ge 3$, other splitting types of 2) would go in the report's numbered list.

I can write the report once the path is allowed, or give the numbered list and the per-$d$ tables inline.
exit 0
