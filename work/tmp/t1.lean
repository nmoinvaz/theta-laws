example (t : Rat) : 0 ≤ t * t := by
  rcases (Rat.le_total : 0 ≤ t ∨ t ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -t := by grind
    have := Rat.mul_nonneg h' h'
    grind
