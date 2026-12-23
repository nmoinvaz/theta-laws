# NOTES (task 35)

- 2026-12-23 10:30 UTC: read docs and Lean files InertBaseG/Sum/Cochain/Join. Prebuilt oleans exist for the Ternary modules.
  Plan: 1) InertBaseEps.lean (Prop 5), 2) InertBaseQ.lean (Lemma Q), 3) InertBaseQ1.lean (both halves), 4) stretch.
- 10:45 UTC: InertBaseQ.lean (Lemma Q i and ii, models q=5 and q=7, 6 mutants) checks, ~700 MB, ~6 s. Next: InertBaseEps.lean (Prop 5).
  Design for Prop 5: qf = e2 on V; d(q∘ξ)=ξ∪ξ; q(ξ+dv)=q(ξ)+β; M''=Mstar ψ (q∘ξ) c ξ; local invariants as a structure with recip/loc/add laws; assembly via InertBaseSum.theorem2_places.
- 10:35 UTC (real clock; the 10:45 above was a typo): InertBaseQ.lean passes (no sorryAx), 712 MB, ~7 s
