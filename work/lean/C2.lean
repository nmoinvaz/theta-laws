import ThetaLaws.Eisenstein

namespace ThetaLaws.Cubic1315

open ThetaLaws

theorem unit_bound (a b : Int) (h : a * a - a * b + b * b = 1) : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by
  have h1 := Int.sq_nonneg (2 * b - a)
  have h2 := Int.sq_nonneg (2 * a - b)
  have e1 : (2 * b - a) ^ 2 = 4 * (b * b) - 4 * (a * b) + a * a := by grind
  have e2 : (2 * a - b) ^ 2 = 4 * (a * a) - 4 * (a * b) + b * b := by grind
  have p1 : 2 ≤ a → 2 * a ≤ a * a := fun h => Int.mul_le_mul_of_nonneg_right h (by omega)
  have p2 : a ≤ -2 → -2 * a ≤ a * a := fun h => by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ -a by omega) (show 0 ≤ -a by omega)
    grind
  have p3 : 2 ≤ b → 2 * b ≤ b * b := fun h => Int.mul_le_mul_of_nonneg_right h (by omega)
  have p4 : b ≤ -2 → -2 * b ≤ b * b := fun h => by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ -b by omega) (show 0 ≤ -b by omega)
    grind
  rw [e1] at h1
  rw [e2] at h2
  generalize a * a = A at *
  generalize b * b = B at *
  generalize a * b = C at *
  omega

/-- Step 1 of (14): `J = u π̄₁` with `N(J) = N(π̄₁)`, `J ≡ -1` and `π̄₁ ≡ 1 (mod 3)` give `J = -π̄₁` -/
theorem J_eq (J pib u : ZW) (hJ : J = u * pib) (hn : ZW.norm J = ZW.norm pib) (hp : ZW.norm pib ≠ 0)
    (hpib : pib.a % 3 = 1 ∧ pib.b % 3 = 0) (hJ3 : J.a % 3 = 2 ∧ J.b % 3 = 0) : J = -pib := by
  have hu : ZW.norm u = 1 := by
    have := ZW.norm_mul u pib
    rw [← hJ, hn] at this
    have h2 : ZW.norm pib * (ZW.norm u - 1) = 0 := by grind
    rcases Int.mul_eq_zero.mp h2 with h | h
    · exact absurd h hp
    · omega
  have hb := unit_bound u.a u.b (by unfold ZW.norm at hu; exact hu)
  have ha : J.a = u.a * pib.a - u.b * pib.b := by rw [hJ]; rfl
  have hb' : J.b = u.a * pib.b + u.b * pib.a - u.b * pib.b := by rw [hJ]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := hb
  obtain ⟨ua, ub⟩ := u
  obtain ⟨Ja, Jb⟩ := J
  obtain ⟨pa, pb⟩ := pib
  simp only at ha hb' hpib hJ3 h1 h2 h3 h4
  suffices h : Ja = -pa ∧ Jb = -pb by rw [h.1, h.2]; rfl
  have hA : (ua = -1 ∨ ua = 0 ∨ ua = 1) := by omega
  have hB : (ub = -1 ∨ ub = 0 ∨ ub = 1) := by omega
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> omega

end ThetaLaws.Cubic1315
