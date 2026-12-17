import ThetaLaws.Congruences.Hexagonal
import ThetaLaws.Congruences.PropT
import ThetaLaws.Congruences.RootInert
import ThetaLaws.Congruences.Higher
import ThetaLaws.Congruences.SignsInert
import ThetaLaws.Congruences.Kappa
import ThetaLaws.Congruences.TheoremC
import ThetaLaws.Congruences.RootSplit
import ThetaLaws.Congruences.RootRam
import ThetaLaws.Congruences.RootEis
import ThetaLaws.Congruences.Quartic
import ThetaLaws.Congruences.PropQ
import ThetaLaws.Congruences.Models

/-!
# The axioms of the main theorems

`lake build ThetaLaws.Congruences.Axioms` prints them. `propext`, `Classical.choice` and `Quot.sound` are Lean's
standard axioms. `Lean.ofReduceBool` would mark a use of `native_decide`.
-/

open ThetaLaws.Congruences

#print axioms fermat_int
#print axioms CongP.fermat
#print axioms congP_int

open ThetaLaws.Congruences.Hexagonal in
section
#print axioms rescale
#print axioms X_eq_V
#print axioms X8_eq_V
#print axioms law39_X1
#print axioms law39_Xm4
#print axioms law39_Xm8
#print axioms law39_X8
#print axioms law40
#print axioms law40_of_48_29_42
#print axioms law46_sq1
#print axioms law46_sq2
#print axioms lambda1_sq
#print axioms law46_lines_squared
#print axioms law46_of_48_29_42
end

open ThetaLaws.Congruences.PropT in
#print axioms propT

open ThetaLaws.Congruences.RootInert in
section
#print axioms Inert.Symbol2.eq_hil
#print axioms Inert.checkWith_congr
#print axioms law131_inert
#print axioms law131_control
#print axioms symbol2_nonempty
end

open ThetaLaws.Congruences.RootSplit in
section
#print axioms law131_d7
#print axioms law131_d7_control
end

open ThetaLaws.Congruences.RootRam in
section
#print axioms law132
#print axioms law132_control
#print axioms law133_i
#print axioms law133_i_control
#print axioms symbol2_nonempty
end

open ThetaLaws.Congruences.RootEis in
section
#print axioms lemmaE_finite
#print axioms law133_sqrt3
#print axioms law133_sqrt3_control
#print axioms symbol2_nonempty
end

open ThetaLaws.Congruences.Quartic in
section
#print axioms law127_finite
#print axioms quartic_control
#print axioms primary_sq
end

open ThetaLaws.Congruences.PropQ in
section
#print axioms lemmaJ_jacobi
#print axioms lemmaJ_gauss
#print axioms lemmaJ_sign
#print axioms lemmaP_split
#print axioms lemmaP_inert
#print axioms propQ
#print axioms primary_pairs
end

open ThetaLaws.Congruences.Higher in
section
#print axioms pairs_symbol
#print axioms propS_induction
end

open ThetaLaws.Congruences.RootInert in
section
#print axioms signs_inert
#print axioms signs_control
end

open ThetaLaws.Congruences.Kappa in
section
#print axioms kappa_table
#print axioms c4_c6
#print axioms c6_sign
#print axioms lemmaK
end

open ThetaLaws.Congruences.TheoremC in
section
#print axioms reflection
#print axioms half_sq
#print axioms orbit_factorials
#print axioms theoremC
#print axioms corollaryQ_sq
end

open ThetaLaws.Congruences.Models in
section
#print axioms symbol4
#print axioms law127_hyps
#print axioms sym7
#print axioms law131_d7_model
#print axioms tame3
#print axioms law133_hyps
#print axioms ideal_zero
#print axioms theoremC_model
end
