# NOTES
2026-12-23T08:11:35Z start. Read docs/lean.md. Plan: items 1 (Lemma G), 2 (261 rank), 3 (fourth powers), 4 (232).
2026-12-23T08:14:43Z item1: InertBaseG.lean started (Grp/Act/s3 lemmas); fixing small errors
2026-12-23T08:15:28Z item1: five identities id1..id5 check in InertBaseG.lean; next lemmaG, stretch, mutants
2026-12-23T08:17:13Z item1 DONE in InertBaseG.lean (lemmaG, lemmaG', d_kappa_cup, stretch, stretch_xi, 8 mutants). TODO: add import to ThetaLaws.lean, docs row, inert-base.md bullet. Observation: d(kappa cup v')=0 so conclusion = d(c cup v').
2026-12-23T08:17:44Z item1 docs done (import, lean.md row, inert-base.md bullet). Starting item 2.
2026-12-23T08:19:11Z item2: writing Inert261Row.lean (duality via pair counting; perp_rowSpace; dim_Y; rank_transpose). built Inert261Rank deps.
2026-12-23T08:20:24Z item2 DONE: Inert261Row.lean (duality, dim_Y, col_size, rank_transpose, 5 mutants), docs row + inert-261.md bullet (also removed false 'not in Lean' sentence on the page) + lean.md (261 rank row edited). 501 MB, ~1-2s. Starting item 3.
2026-12-23T08:22:36Z item3 design: Hensel over any Lean.Grind.CommRing (x=1+8y, y'=y+p s+8 p y s, s' = s g + x^4 p(6s^2+32ps^3+64p^2s^4), g=1+16y+192y^2+1024y^3+2048y^4); then GI=Gaussian ints CommRing instance; then ElemSymbol4 -> Quartic.Symbol4 (class bimultiplicativity from continuity+Hensel+Z/4 killing 4th powers)
2026-12-23T08:25:58Z item3: GaussHensel.lean has GI CommRing + hensel_gen + hensel_four (checks). Next: OddG/inverse/mutants in GaussHensel; then QuarticElem.lean (ElemSymbol4 -> Symbol4; needs build of Quartic, running).
2026-12-23T08:29:27Z item3: GaussHensel.lean DONE and checks (726 MB, 4 s). Quartic.lean cannot be built (>4.4GB, 'peaks near 5GB' per results/lean_congruences.txt) so no file may import it. Plan: QuarticElem.lean independent of Quartic (copy mul32/isU), proves Symbol4 fields from ElemSymbol4; join file against stub only, not in ThetaLaws.lean.
