# NOTES (task 35)

- 2026-12-23 10:30 UTC: read docs and Lean files InertBaseG/Sum/Cochain/Join. Prebuilt oleans exist for the Ternary modules.
  Plan: 1) InertBaseEps.lean (Prop 5), 2) InertBaseQ.lean (Lemma Q), 3) InertBaseQ1.lean (both halves), 4) stretch.
- 10:45 UTC: InertBaseQ.lean (Lemma Q i and ii, models q=5 and q=7, 6 mutants) checks, ~700 MB, ~6 s. Next: InertBaseEps.lean (Prop 5).
  Design for Prop 5: qf = e2 on V; d(q∘ξ)=ξ∪ξ; q(ξ+dv)=q(ξ)+β; M''=Mstar ψ (q∘ξ) c ξ; local invariants as a structure with recip/loc/add laws; assembly via InertBaseSum.theorem2_places.
- 10:35 UTC (real clock; the 10:45 above was a typo): InertBaseQ.lean passes (no sorryAx), 712 MB, ~7 s
- 10:42 UTC: InertBaseEps.lean: qform, d_qxi, q_shift, Mpp_tilde, places_eps, Loc, prop5, b1_B2_noeps compile (509 MB). Next: models (Z/4 x Z/2), mutants, axioms prints.
- 10:45 UTC: InertBaseEps.lean complete and passing (558 MB, ~4 s): prop5, model (Z/4xZ/2), 7 place mutants, 6 cochain mutants. Next: item 3 (InertBaseHalvesBoth.lean), then docs.
- 10:50 UTC: InertBaseBoth.lean (item 3) passes, 524 MB. Items 1-3 Lean done. Next: docs rows, md sections, ThetaLaws.lean imports; then stretch item 4.
- 10:52 UTC: docs done: lean-ternary.md 3 rows (813 math), inert-base-2.md ## Lean (208), inert-base.md 3 bullets (1067), ThetaLaws.lean imports. Next: stretch item 4 ((257) Step 5), then report.
- 10:56 UTC: stretch Inert257Frob.lean passes (572 MB): V x| S3 = S4, parity, rank_frob, corollary, models, mutants. docs row added; Inert257.lean docstring edited (Step 5 pointer). Next: rebuild Inert257 + dependents, final checks of all 5 files with times, REPORT.
