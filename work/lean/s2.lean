open Lean.Grind
variable {R : Type} [CommRing R]
#check @Semiring.pow_add
#check @Semiring.pow_mul
#check @CommSemiring.mul_pow
#check @Semiring.pow_succ
#check @Ring.intCast_neg
#check @Semiring.natCast_pow
#check @Ring.neg_pow
example (a b : R) (n : Nat) : (a*b)^n = a^n*b^n := by exact?
example (a : R) (m n : Nat) : (a^m)^n = a^(m*n) := by exact?
example (a : R) (m n : Nat) : a^m * a^n = a^(m+n) := by exact?
example : ((2:Nat):Fin 13) = 2 := by decide
example (n : Nat) : ((n : Int) : R) = (n : R) := by exact?
