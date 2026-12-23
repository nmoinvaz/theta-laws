theorem hensel_step {R : Type} [Lean.Grind.CommRing R] (y s p : R) :
    (1 + 8 * (y + p * s + 8 * p * y * s)) ^ 4 =
      (1 + 8 * y) ^ 4 - 32 * p * s + 64 * p *
        (s * (1 + 16 * y + 192 * y ^ 2 + 1024 * y ^ 3 + 2048 * y ^ 4) +
          (1 + 8 * y) ^ 4 * p * (6 * s ^ 2 + 32 * p * s ^ 3 + 64 * p ^ 2 * s ^ 4)) := by
  grind

#check @hensel_step
example : (1 : Int) = 1 := rfl
theorem hensel_step_int (y s p : Int) :
    (1 + 8 * (y + p * s + 8 * p * y * s)) ^ 4 =
      (1 + 8 * y) ^ 4 - 32 * p * s + 64 * p *
        (s * (1 + 16 * y + 192 * y ^ 2 + 1024 * y ^ 3 + 2048 * y ^ 4) +
          (1 + 8 * y) ^ 4 * p * (6 * s ^ 2 + 32 * p * s ^ 3 + 64 * p ^ 2 * s ^ 4)) := by
  grind
