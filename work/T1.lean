#check @Nat.decidableLoHi
#check @Nat.decidableBallLT
example : ∀ g, 3 ≤ g → g < 12 → g * g < 200 := by decide +kernel
