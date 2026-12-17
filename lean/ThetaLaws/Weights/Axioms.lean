import ThetaLaws.Weights

/-! The axioms of each main theorem of the weights modules. Every one should list only `propext`,
`Classical.choice` and `Quot.sound`: no `sorryAx`, no `Lean.ofReduceBool`. -/

open ThetaLaws.Weights ThetaLaws.Weights.InertP ThetaLaws.Weights.TwoAdic ThetaLaws.Weights.TwoAdicSeq

#print axioms fermat
#print axioms four_dvd_phi
#print axioms usum_reflect
#print axioms usum_id
#print axioms Setting.eight_dvd_n
#print axioms Setting.four_dvd_f
#print axioms Setting.r_eq
#print axioms Setting.sig_add
#print axioms Setting.sig_unit
#print axioms Setting.sig_sig
#print axioms Setting.sig_ne
#print axioms Setting.r_even_ge
#print axioms Setting.sum_k
#print axioms Setting.sum_r
#print axioms Setting.cover_12
#print axioms Setting.cover_123
#print axioms Setting.cover_12_r
#print axioms Setting.cover_123_r
#print axioms Setting.zero_only
#print axioms Setting.zero_only_r
#print axioms jf_one_ge
#print axioms d1_terms
#print axioms j_r_zero
#print axioms j_zero_r
#print axioms jf_mono
#print axioms legendre
#print axioms r_even_of_s_odd
#print axioms chi_trivial_iff
#print axioms chi_omegaK_iff
#print axioms u_pow
#print axioms Setting.u_pow_sum_r
#print axioms Setting.two_pow_sum_k
#print axioms Setting.pow_sum_k_div_four

#print axioms lemma0
#print axioms HidaTilouineIE.floor
#print axioms HidaTilouineTwistIE.congr
#print axioms Dv.prod_sub_prod
#print axioms Dv.agree
#print axioms lemma3_const
#print axioms lemma3_wp
#print axioms lemma3_val
#print axioms lemma3_norms
#print axioms lemma3_vE0
#print axioms lemmaE
#print axioms lemma6_parity
#print axioms theorem1
#print axioms delta_one
#print axioms delta_eq
#print axioms prop2_units
#print axioms e0_factor
#print axioms e0_factor_page_false
#print axioms e0_residue
#print axioms six_pow
#print axioms b_le
#print axioms InC.add
#print axioms InC.mul
#print axioms InD.mul'
#print axioms InC.const
#print axioms InC.of_two_mul
#print axioms InC.geom
#print axioms InC.halfSeq
#print axioms two_halfSeq
#print axioms HidaTilouineSeqIE.inC
#print axioms InC.twist
#print axioms Zseq_eq
#print axioms theorem2a
#print axioms theorem2_residue
#print axioms theorem2_even
#print axioms theorem2_odd
#print axioms theorem2b
#print axioms theorem2b'
#print axioms c_core
#print axioms theorem2c
#print axioms law152
