/-!
# (28) squared: `twists-28.md`, Step 2

The period algebra of Step 2, over any ordered field `R` standing for `ℝ`. The real numbers that appear, `π`, the
theta constants, the periods and the L-values, are variables; the cited formulas that tie them together are
hypotheses; and the algebraic factors `√2`, `√3`, `3^{1/4}`, `12^{1/4}`, `√(9 + 6√3)`, `√(2 + √3)` and `√p` are
variables pinned down by their defining equations and their signs.
-/

open Lean.Grind Std

namespace ThetaLaws.Ternary

section Field

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mul_cancel_right {a b c : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have e1 : a = a * c * c⁻¹ := by rw [Semiring.mul_assoc, Field.mul_inv_cancel hc, Semiring.mul_one]
  have e2 : b = b * c * c⁻¹ := by rw [Semiring.mul_assoc, Field.mul_inv_cancel hc, Semiring.mul_one]
  rw [e1, e2, h]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mul_ne_zero' {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  apply ha
  have : a = a * b * b⁻¹ := by rw [Semiring.mul_assoc, Field.mul_inv_cancel hb, Semiring.mul_one]
  rw [this, h, Semiring.zero_mul]

theorem pos_sq_inj {x y : R} (hx : 0 < x) (hy : 0 < y) (h : x * x = y * y) : x = y := by
  have h0 : (x - y) * (x + y) = 0 := by grind
  have hp : x + y ≠ 0 := by grind
  grind

/-- the positive algebraic numbers of Step 2, by their defining equations -/
structure Roots (R : Type) [Field R] [LE R] [LT R] where
  /-- `√2` -/
  s2 : R
  /-- `√3` -/
  s3 : R
  /-- `3^{1/4}` -/
  t : R
  /-- `12^{1/4}` -/
  f : R
  /-- `√(9 + 6√3)` -/
  r : R
  /-- `√(2 + √3)` -/
  u : R
  s2_pos : 0 < s2
  s3_pos : 0 < s3
  t_pos : 0 < t
  f_pos : 0 < f
  r_pos : 0 < r
  u_pos : 0 < u
  s2_sq : s2 * s2 = 2
  s3_sq : s3 * s3 = 3
  t_four : t * t * (t * t) = 3
  f_four : f * f * (f * f) = 12
  r_sq : r * r = 9 + 6 * s3
  u_sq : u * u = 2 + s3

variable (A : Roots R)

/-- `(3^{1/4})² = √3` -/
theorem Roots.t_sq : A.t * A.t = A.s3 :=
  pos_sq_inj (OrderedRing.mul_pos A.t_pos A.t_pos) A.s3_pos (by rw [A.t_four, A.s3_sq])

/-- `12^{1/4} = √2 · 3^{1/4}` -/
theorem Roots.f_eq : A.f = A.s2 * A.t := by
  have h1 : A.f * A.f = 2 * A.s3 := by
    apply pos_sq_inj (OrderedRing.mul_pos A.f_pos A.f_pos)
      (OrderedRing.mul_pos (by grind) A.s3_pos)
    rw [A.f_four]; have := A.s3_sq; grind
  apply pos_sq_inj A.f_pos (OrderedRing.mul_pos A.s2_pos A.t_pos)
  have := A.t_sq; have := A.s2_sq; grind

/-- `√(2 + √3)/√(9 + 6√3) = 3^{-3/4}`, as `√(2 + √3) · 3^{3/4} = √(9 + 6√3)` -/
theorem Roots.u_t3 : A.u * (A.t * A.t * A.t) = A.r := by
  apply pos_sq_inj (OrderedRing.mul_pos A.u_pos (OrderedRing.mul_pos (OrderedRing.mul_pos A.t_pos A.t_pos) A.t_pos))
    A.r_pos
  have := A.t_sq; have := A.u_sq; have := A.s3_sq; have := A.r_sq
  have e : A.u * (A.t * A.t * A.t) * (A.u * (A.t * A.t * A.t)) = (A.u * A.u) * (A.t * A.t) * (A.t * A.t) * (A.t * A.t) := by
    grind
  rw [e]; grind

/-- **The cited formulas of Step 2** at a prime `p ≡ 1 (mod 12)`, in `R`.

* `L9`, `L10`: the first lines of (9) and (10), with `M_p` and `M'_p` from their third lines, as proved in
  `congruent-hexagonal.md`: `L(E^{(p)}, 1) = 12π θ₄² M_p²/(√(9 + 6√3) √p)` and
  `L(E^{(-2p)}, 1) = 4π θ₃² (M'_p)²/(12^{1/4} √p)`, with `θ₃`, `θ₄` at `√-3`.
* `L29a`, `L29b`: (29) at `d = p` and at `n = 2p` (`law29_first`, `law29_second`), with `(p/3) = 1` and
  `(2p/3) = -1`, and `Λ₊ = L√p/Ω⁺`, `Λ₋ = L√(2p)/Ω⁻`: `8 L(E^{(p)}, 1) √p = Ω⁺ c₂ w²` and
  `16 L(E^{(-2p)}, 1) √2 √p = Ω⁻ g²`, with `w = J - 2K` and `g = I(2p) - J(2p)`.
* `per`, `perm`: the periods, `Ω⁺ = 6π θ₄²/√(9 + 6√3)` and `Ω⁻ = Ω⁺/√3` (`check29.py`, part 4, to 60 digits; the
  Chowla–Selberg values of `θ₄(√-3)` and of `Ω⁺` through `Γ(1/3)`).
* `theta`: `θ₄² = θ₃² √(2 + √3)/2` at `√-3`, as in `twists-29.md`. -/
structure Step2Hyp (A : Roots R) where
  pi : R
  th3 : R
  th4 : R
  Op : R
  Om : R
  sp : R
  L1 : R
  L2 : R
  M : R
  M' : R
  c2 : R
  w : R
  g : R
  pi_pos : 0 < pi
  th3_ne : th3 ≠ 0
  th4_ne : th4 ≠ 0
  sp_pos : 0 < sp
  L9 : L1 * A.r * sp = 12 * pi * th4 ^ 2 * M ^ 2
  L10 : L2 * A.f * sp = 4 * pi * th3 ^ 2 * M' ^ 2
  L29a : 8 * L1 * sp = Op * c2 * w ^ 2
  L29b : 16 * L2 * A.s2 * sp = Om * g ^ 2
  per : Op * A.r = 6 * pi * th4 ^ 2
  perm : Om * A.s3 = Op
  theta : 2 * th4 ^ 2 = th3 ^ 2 * A.u

variable {A}

/-- **Step 2, first line**: `M_p² = c₂ (J - 2K)²/16`.
Weaker: over any ordered field, with the L-value, periods and theta constants as variables tied by the cited formulas
of `Step2Hyp`. -/
theorem step2_first (H : Step2Hyp A) : 16 * H.M ^ 2 = H.c2 * H.w ^ 2 := by
  have h1 := H.L9; have h2 := H.L29a; have h3 := H.per
  have hr := A.r_pos; have hs := H.sp_pos; have hp := H.pi_pos; have ht := H.th4_ne
  have hr' : A.r ≠ 0 := by grind
  have hs' : H.sp ≠ 0 := by grind
  have hp' : H.pi ≠ 0 := by grind
  have ht2 : H.th4 ^ 2 ≠ 0 := by grind
  -- 8 · 12π θ₄² M² = Ω⁺ r c₂ w² = 6π θ₄² c₂ w²
  have e : 8 * (12 * H.pi * H.th4 ^ 2 * H.M ^ 2) = 6 * H.pi * H.th4 ^ 2 * (H.c2 * H.w ^ 2) := by
    rw [← h1, ← h3]; grind
  have e2 : (H.pi * H.th4 ^ 2) * (16 * H.M ^ 2) = (H.pi * H.th4 ^ 2) * (H.c2 * H.w ^ 2) := by grind
  have hne : H.pi * H.th4 ^ 2 ≠ 0 := by grind
  grind

/-- **Step 2, second line**: `(M'_p)² = (I(2p) - J(2p))²/64`. Weaker in the same way as `step2_first`. -/
theorem step2_second (H : Step2Hyp A) : 64 * H.M' ^ 2 = H.g ^ 2 := by
  have h1 := H.L10; have h2 := H.L29b; have h3 := H.per; have h4 := H.perm; have h5 := H.theta
  have hf := A.f_eq; have hu := A.u_t3; have ht := A.t_sq; have ht4 := A.t_four; have hs3 := A.s3_sq
  have hs2 := A.s2_sq
  have hr := A.r_pos; have hs := H.sp_pos; have hp := H.pi_pos; have hθ := H.th3_ne
  have hT := A.t_pos; have hS2 := A.s2_pos
  have hθ2 : H.th3 ^ 2 ≠ 0 := by grind
  -- 16 L₂ √2 √p · 12^{1/4} = Ω⁻ g² · √2 · 3^{1/4}, and both sides reduce to π θ₃² times a constant
  have e1 : 16 * (4 * H.pi * H.th3 ^ 2 * H.M' ^ 2) * A.s2 = H.Om * H.g ^ 2 * A.f := by
    rw [← h1, ← h2]; grind
  -- Ω⁻ f = Ω⁺ f/√3, Ω⁺ = 6π θ₄²/r = 3π θ₃² u/r = 3π θ₃²/t³, f = √2 t
  have e2 : H.Om * A.f * (A.s3 * A.r) = 3 * H.pi * H.th3 ^ 2 * A.u * A.f := by
    have : H.Om * A.s3 * A.r = 6 * H.pi * H.th4 ^ 2 := by rw [h4, h3]
    grind
  have e3 : H.Om * A.f = H.pi * H.th3 ^ 2 * A.s2 := by
    have hr' : A.s3 * A.r ≠ 0 := by
      have := OrderedRing.mul_pos A.s3_pos hr; grind
    -- 3 u f = 3 u √2 t, and 3 = t⁴, u t³ = r, s3 = t²
    have : 3 * H.pi * H.th3 ^ 2 * A.u * A.f = H.pi * H.th3 ^ 2 * A.s2 * (A.s3 * A.r) := by
      rw [hf, ← hu, ← ht]
      have : (3 : R) = A.t * A.t * (A.t * A.t) := ht4.symm
      rw [this]; grind
    exact mul_cancel_right hr' (by rw [e2, this])
  have hpθ : H.pi * H.th3 ^ 2 * A.s2 ≠ 0 :=
    mul_ne_zero' (mul_ne_zero' (by grind) hθ2) (by grind)
  have e4 : (64 * H.M' ^ 2) * (H.pi * H.th3 ^ 2 * A.s2) = H.g ^ 2 * (H.pi * H.th3 ^ 2 * A.s2) := by
    rw [← e3]; grind
  exact mul_cancel_right hpθ e4

/-- **Step 2, third line**: with `(2/𝔓)₁₂² = (2/p)(2/q)₃²` and `((3/p)₄ ι)² = (2/p)`, the third line of (28) squared,
`12 (2/𝔓)₁₂² M_p² = ¾ c₂ (2/q)₃² ((3/p)₄ ι)² (J - 2K)²`, is the first line squared. `ζ` is `(2/q)₃²`, a root of unity,
and `χ = (2/p) = ±1`. Weaker: the symbols are variables with `ζ ≠ 0` and `χ² = 1` only. -/
theorem step2_third {M c2 w ζ χ : R} (hζ : ζ ≠ 0) (hχ : χ * χ = 1) :
    12 * (χ * ζ) * M ^ 2 = 3 / 4 * c2 * ζ * χ * w ^ 2 ↔ 16 * M ^ 2 = c2 * w ^ 2 := by
  have hχ' : χ ≠ 0 := by intro h; rw [h] at hχ; grind
  constructor
  · intro h
    have : (χ * ζ) * (16 * M ^ 2) = (χ * ζ) * (c2 * w ^ 2) := by grind
    have hne : χ * ζ ≠ 0 := by grind
    grind
  · intro h; grind

/-- **Step 2, fourth line**: the fourth line of (28) is `±` the second, so its square is the second squared.
Weaker: `δ` is any `δ` with `δ² = 1`. -/
theorem step2_fourth {M' x δ : R} (hδ : δ * δ = 1) : (M' ^ 2 = (δ * x) ^ 2 ↔ M' ^ 2 = x ^ 2) := by
  have : (δ * x) ^ 2 = x ^ 2 := by grind
  rw [this]

/-! ## Step 4: (30) and the first line of (31), squared -/

/-- the period `Ω⁻` against `12^{1/4}`: `Ω⁻ 12^{1/4} = π θ₃² √2`, from `Ω⁺ = 6π θ₄²/√(9 + 6√3)`, `Ω⁻ = Ω⁺/√3` and
`θ₄² = θ₃² √(2 + √3)/2` -/
theorem period_minus (A : Roots R) {pi th3 th4 Op Om : R} (per : Op * A.r = 6 * pi * th4 ^ 2)
    (perm : Om * A.s3 = Op) (theta : 2 * th4 ^ 2 = th3 ^ 2 * A.u) : Om * A.f = pi * th3 ^ 2 * A.s2 := by
  have hf := A.f_eq; have hu := A.u_t3; have ht := A.t_sq; have ht4 := A.t_four
  have hr' : A.s3 * A.r ≠ 0 := by have := OrderedRing.mul_pos A.s3_pos A.r_pos; grind
  have e2 : Om * A.f * (A.s3 * A.r) = 3 * pi * th3 ^ 2 * A.u * A.f := by
    have : Om * A.s3 * A.r = 6 * pi * th4 ^ 2 := by rw [perm, per]
    grind
  have : 3 * pi * th3 ^ 2 * A.u * A.f = pi * th3 ^ 2 * A.s2 * (A.s3 * A.r) := by
    rw [hf, ← hu, ← ht]
    have : (3 : R) = A.t * A.t * (A.t * A.t) := ht4.symm
    rw [this]; grind
  exact mul_cancel_right hr' (by rw [e2, this])

/-- **Step 4, (30) first line squared** at squarefree `n ≡ 1 (mod 4)` with every prime factor `≡ 1 (mod 3)`. With
`X = |θ(τ)|²`, `√n` as `sn`, (29) at `d = n` (`8 L(E^{(n)}, 1) √n = Ω⁺ c₂ w²`, `w = J(n) - 2K(n)`) and the period
`Ω⁺`: the squared line `X = ¾ c₂ θ₄² w² √n` holds exactly when `Z₁(n)`: `L(E^{(n)}, 1) √(9 + 6√3) n = π X`.

Weaker: the passage from (30) to its squared form, taking complex moduli with `|Q_q|² = √n` by (7), is not
formalized; `R` has no complex structure. -/
theorem step4_first (A : Roots R) {L X pi th4 sn c2 w Op : R} (hpi : 0 < pi)
    (h29 : 8 * L * sn = Op * c2 * w ^ 2) (per : Op * A.r = 6 * pi * th4 ^ 2) :
    X = 3 / 4 * c2 * th4 ^ 2 * w ^ 2 * sn ↔ L * A.r * (sn * sn) = pi * X := by
  have e : 4 * (L * sn * A.r) = 3 * pi * th4 ^ 2 * c2 * w ^ 2 := by
    have : 8 * L * sn * A.r = Op * A.r * c2 * w ^ 2 := by rw [h29]; grind
    rw [per] at this; grind
  have hp' : pi ≠ 0 := by grind
  constructor
  · intro h; rw [h]; grind
  · intro h
    apply mul_cancel_right hp'
    grind

/-- **Step 4, (30) second line and (31) first line, squared.** With `Y = |θ(τ + ½)|²` (or `|S|²`), `g = I(2n) - J(2n)`
(equal to `J'(n) - 3K'(n)` by Step 1, `law31_second`), (29) at `n = 2n` (`16 L(E^{(-2n)}, 1) √2 √n = Ω⁻ g²`) and
`period_minus`: the squared line `Y = θ₃² g² √n/16` holds exactly when `Z₂(n)` (or `Z₃(n)`):
`L(E^{(-2n)}, 1) 12^{1/4} n = π Y`. Weaker in the same way as `step4_first`. -/
theorem step4_second (A : Roots R) {L Y pi th3 sn g Om : R} (hpi : 0 < pi)
    (h29 : 16 * L * A.s2 * sn = Om * g ^ 2) (hOm : Om * A.f = pi * th3 ^ 2 * A.s2) :
    Y = 1 / 16 * th3 ^ 2 * g ^ 2 * sn ↔ L * A.f * (sn * sn) = pi * Y := by
  have hs2 : A.s2 ≠ 0 := by have := A.s2_pos; grind
  have e : 16 * L * sn * A.f = pi * th3 ^ 2 * g ^ 2 := by
    apply mul_cancel_right hs2
    have : 16 * L * A.s2 * sn * A.f = Om * A.f * g ^ 2 := by rw [h29]; grind
    rw [hOm] at this; grind
  have hp' : pi ≠ 0 := by grind
  constructor
  · intro h; rw [h]; grind
  · intro h
    apply mul_cancel_right hp'
    grind

end Field

end ThetaLaws.Ternary
