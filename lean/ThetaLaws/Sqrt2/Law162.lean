import ThetaLaws.Sqrt2.Law160

/-!
# Law (162): the root of its square

`proofs/sqrt-2.md`, "## Law (162), up to an eighth root of unity". With `φ = x ∘ [√-2]`,
`φ(X) - e₁ = -(X + √2)²/(2X)`, so `R₃² = (-2)^m R R₁` and `(R₃λ)² = (-2)^m (Rλ)(R₁λ)`. The square of (162) has the
root `ζ₁₆^{2xy} = i^{xy}`, and (160) and (161) give `(-2)^m σ_n χ₈(x) ζ₈^{-xy}`, so the two agree when
`i^{xy} = ±σ_n χ₈(x)`, the sign that of `(-2)^m`. At `y` even, `σ_n χ₈(x) = (-1)^{y/2}` by `law158_sigma`; at `y` odd,
`-σ_n χ₈(x) = i χ₋₄(y) χ₈(x)`. This file proves both as congruences of the exponent of `i` mod 4. The formula for
`x ∘ [√-2]` is Vélu's and is cited.
-/

namespace ThetaLaws.Sqrt2

/-- **Law (162), `y` even.** `i^{xy} = (-1)^{y/2}` at odd `x`: `xy ≡ 2 (y/2) (mod 4)`. -/
theorem law162_root_even {x y : Int} (hx : x % 2 = 1) (hy : y % 2 = 0) : (x * y) % 4 = (2 * (y / 2)) % 4 := by
  obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t := ⟨y / 2, by omega⟩
  have h := Int.mul_emod x t 2
  rw [hx] at h
  rw [show x * (2 * t) = 2 * (x * t) by grind, show 2 * t / 2 = t by omega]
  omega

/-- **Law (162), `y` odd.** `i^{xy} = i χ₋₄(y) χ₈(x)` at `x ≡ 1, 3 (mod 8)`: `xy ≡ 1 (mod 4)` exactly when
`χ₋₄(y) χ₈(x) = 1`. -/
theorem law162_root_odd {x y : Int} (hx : x % 8 = 1 ∨ x % 8 = 3) (hy : y % 2 = 1) :
    (x * y) % 4 = if chi4 y * chi8 x = 1 then 1 else 3 := by
  have h := Int.mul_emod x y 4
  have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx <;> rcases hy4 with hy' | hy' <;>
    rw [show x % 4 = (x % 8) % 4 by omega, hx, hy'] at h <;> simp [chi4, chi8, hx, hy'] <;> omega

end ThetaLaws.Sqrt2
