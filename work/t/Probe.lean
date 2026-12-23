#check @Fin.add_assoc
#check @Fin.add_comm
#check @Fin.zero_add
#check @Fin.neg_add_cancel
#check @Fin.add_zero
example : ∀ x : Fin 48, -x + x = 0 := by decide
