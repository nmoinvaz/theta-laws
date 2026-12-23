example (M k : Nat) : (2:Int)^(M+k) = 2^M * 2^k := by exact Int.pow_add 2 M k
example (M k : Nat) : (2:Int)^(M+k) = 2^M * 2^k := by grind
#check @Int.pow_dvd_pow_iff
#check @Nat.pow_dvd_pow
