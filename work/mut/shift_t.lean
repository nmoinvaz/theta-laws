theorem shift_core (x1 x2 x3 x4 z a b y1 y2 y3 y4 y5 y6 : Nat) (la : a < 2) (lb : b < 2)
    (hga : z = (a + b) % 2) (hb : (y3 + y1 + y5) % 2 = (y4 + y2 + y6) % 2)
    (e : ((b * y2 + x1) % 2 + (z * y2 + x2) % 2 + (a * y6 + x3) % 2 + (a * y4 + x4) % 2) % 2 = 0) :
    ((b * y1 + x1) % 2 + (z * y1 + x2) % 2 + (a * y5 + x3) % 2 + (a * y3 + x4) % 2) % 2 = 0 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    simp at hga <;> subst hga <;> simp only [Nat.zero_mul, Nat.one_mul] at e ⊢ <;> omega
