import ThetaLaws.Congruences.Hexagonal
import ThetaLaws.Congruences.PropT
import ThetaLaws.Congruences.RootInert
import ThetaLaws.Congruences.Higher
import ThetaLaws.Congruences.SignsInert
import ThetaLaws.Congruences.Kappa
import ThetaLaws.Congruences.TheoremC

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
