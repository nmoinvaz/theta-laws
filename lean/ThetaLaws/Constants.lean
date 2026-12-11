/-!
# The constants of law (19) in `ℤ[√3]`

`a + b√3` is the pair `⟨a, b⟩`. The constants `c_φ` of (19) come from the per-line identity
`√(2√3) T_u = (p/π)[(√3 + 1) E_1 + (√3 - 1) E_2]`, once only `E_1` or only `E_2` is left.
-/

namespace ThetaLaws

/-- `a + b√3` -/
structure ZS where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZS

instance : Add ZS := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub ZS := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
/-- `(a + b√3)(c + d√3) = (ac + 3bd) + (ad + bc)√3` -/
instance : Mul ZS := ⟨fun x y => ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : OfNat ZS n := ⟨⟨n, 0⟩⟩

/-- `√3` -/
def s3 : ZS := ⟨0, 1⟩

theorem s3_sq : s3 * s3 = 3 := by decide

/-- `(3(√3 + 1))² = (9 + 6√3)(2√3)`, so `3(√3 + 1)/√(2√3) = √(9 + 6√3)` -/
theorem c_one : (3 * (s3 + 1)) * (3 * (s3 + 1)) = (9 + 6 * s3) * (2 * s3) := by decide

/-- `(3(√3 - 1))² = (6√3 - 9)(2√3)`, so `3(√3 - 1)/√(2√3) = √(6√3 - 9)` -/
theorem c_w : (3 * (s3 - 1)) * (3 * (s3 - 1)) = (6 * s3 - 9) * (2 * s3) := by decide

/-- `√3 + 1 = (2 + √3)(√3 - 1)`, so `c` at `φ(w) = 1` is `2 + √3` times `c` at `φ(w) = ω` -/
theorem c_ratio : s3 + 1 = (2 + s3) * (s3 - 1) := by decide

/-- `6√3 - 9 > 0`, as `(6√3)² = 108 > 81 = 9²`; and `√3 - 1 > 0`, as `3 > 1`. Both square roots above are
of positive numbers, and `3(√3 - 1) > 0` takes the positive root. -/
theorem c_w_pos : (9 : Int) * 9 < 6 * 6 * 3 ∧ (1 : Int) * 1 < 3 := by decide

end ZS

/-- The per-line combination: with `(2√3ν/π) E_1 = a + √3 ηα` and `(2√3ν/π) E_2 = a - √3 ηα`,
`(√3 + 1)(a + √3 h) + (√3 - 1)(a - √3 h) = 2√3 (a + h)` with `h = ηα`. It holds for any `s` in any commutative
ring, so it needs no `s² = 3`. -/
theorem line_comb {R : Type} [Lean.Grind.CommRing R] (s a h : R) :
    (s + 1) * (a + s * h) + (s - 1) * (a - s * h) = 2 * s * (a + h) := by
  grind

theorem line_comb_int (s a h : Int) :
    (s + 1) * (a + s * h) + (s - 1) * (a - s * h) = 2 * s * (a + h) :=
  line_comb s a h

end ThetaLaws
