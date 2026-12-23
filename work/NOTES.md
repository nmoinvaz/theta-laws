# NOTES
2026-12-23T08:11:35Z start. Read docs/lean.md. Plan: items 1 (Lemma G), 2 (261 rank), 3 (fourth powers), 4 (232).
2026-12-23T08:14:43Z item1: InertBaseG.lean started (Grp/Act/s3 lemmas); fixing small errors
2026-12-23T08:15:28Z item1: five identities id1..id5 check in InertBaseG.lean; next lemmaG, stretch, mutants
2026-12-23T08:17:13Z item1 DONE in InertBaseG.lean (lemmaG, lemmaG', d_kappa_cup, stretch, stretch_xi, 8 mutants). TODO: add import to ThetaLaws.lean, docs row, inert-base.md bullet. Observation: d(kappa cup v')=0 so conclusion = d(c cup v').
2026-12-23T08:17:44Z item1 docs done (import, lean.md row, inert-base.md bullet). Starting item 2.
2026-12-23T08:19:11Z item2: writing Inert261Row.lean (duality via pair counting; perp_rowSpace; dim_Y; rank_transpose). built Inert261Rank deps.
2026-12-23T08:20:24Z item2 DONE: Inert261Row.lean (duality, dim_Y, col_size, rank_transpose, 5 mutants), docs row + inert-261.md bullet (also removed false 'not in Lean' sentence on the page) + lean.md (261 rank row edited). 501 MB, ~1-2s. Starting item 3.
