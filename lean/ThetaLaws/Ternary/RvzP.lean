import ThetaLaws.Ternary.RvzF

/-!
# Lemma P of `rvz-twists.md`: the periods

`λ = θ₂⁴/θ₃⁴` at each point is a root of the sextic `256 (1 - λ + λ²)³ = j λ² (1 - λ)²` for its `j`, and its numerical
value picks the root. `lam_*` check each root and its `λ(1 - λ)` exactly, over any field with `√±d`.

Then `P7`, `P4` and `P3`, over an ordered field `R` standing for `ℝ`. The theta and eta values are positive reals or
squared moduli, and the algebraic factors are positive roots pinned down by their defining equations. The cited
inputs are hypotheses: Jacobi's `16 η¹² = θ₃¹² λ (1 - λ)` and `θ₃⁴ = θ₂⁴ + θ₄⁴`;
`θ₃(τ) = e^{-πi/12} η((τ+1)/2)²/η(τ)`, in modulus; the invariance of `Im(τ)^{1/2} |η(τ)|²` under `SL₂(ℤ)`; and
Chowla–Selberg's values of `|η|` and the periods.
-/

namespace ThetaLaws.Ternary.Rvz

open Lean.Grind Std

section Lambda

variable {V : Type} [Field V] [IsCharP V 0]

/-- `j = 256 (1 - λ + λ²)³/(λ (1 - λ))²`, with the denominator cleared -/
def Sextic (j l : V) : Prop := 256 * (1 - l + l ^ 2) ^ 3 = j * (l * (1 - l)) ^ 2

omit [IsCharP V 0] in
theorem sextic_of {j l c : V} (h : l * (1 - l) = c) (hj : 256 * (1 - c) ^ 3 = j * c ^ 2) : Sextic j l := by
  unfold Sextic
  have e : 1 - l + l ^ 2 = 1 - l * (1 - l) := by grind
  rw [e, h]; exact hj

/-- `λ(√-7) = 1/2 - 3√7/16`: `λ(1 - λ) = 1/256`, `j = 255³` -/
theorem lam_sqrt7 {s : V} (hs : s * s = 7) :
    (1 / 2 - 3 * s / 16) * (1 - (1 / 2 - 3 * s / 16)) = 1 / 256 ∧ Sextic (16581375 : V) (1 / 2 - 3 * s / 16) := by
  have h : (1 / 2 - 3 * s / 16) * (1 - (1 / 2 - 3 * s / 16)) = (1 / 256 : V) := by grind
  exact ⟨h, sextic_of h (by grind)⟩

/-- `λ(z') = 1/2 + 3√-7/2`: `λ(1 - λ) = 16`, `j = -15³` -/
theorem lam_zprime {s : V} (hs : s * s = -7) :
    (1 / 2 + 3 * s / 2) * (1 - (1 / 2 + 3 * s / 2)) = 16 ∧ Sextic (-3375 : V) (1 / 2 + 3 * s / 2) := by
  have h : (1 / 2 + 3 * s / 2) * (1 - (1 / 2 + 3 * s / 2)) = (16 : V) := by grind
  exact ⟨h, sextic_of h (by grind)⟩

/-- `λ(i) = 1/2`: `λ(1 - λ) = 1/4`, `j = 1728` -/
theorem lam_i : (1 / 2 : V) * (1 - 1 / 2) = 1 / 4 ∧ Sextic (1728 : V) (1 / 2) := by
  have h : (1 / 2 : V) * (1 - 1 / 2) = 1 / 4 := by grind
  exact ⟨h, sextic_of h (by grind)⟩

/-- `λ(√-3) = (2 - √3)/4`: `λ(1 - λ) = 1/16`, `j = 54000` -/
theorem lam_sqrt3 {s : V} (hs : s * s = 3) :
    (2 - s) / 4 * (1 - (2 - s) / 4) = 1 / 16 ∧ Sextic (54000 : V) ((2 - s) / 4) := by
  have h : (2 - s) / 4 * (1 - (2 - s) / 4) = (1 / 16 : V) := by grind
  exact ⟨h, sextic_of h (by grind)⟩

/-- `λ(z₃) = (1 + √-3)/2`: `λ(1 - λ) = 1`, `j = 0` -/
theorem lam_z3 {s : V} (hs : s * s = -3) :
    (1 + s) / 2 * (1 - (1 + s) / 2) = 1 ∧ Sextic (0 : V) ((1 + s) / 2) := by
  have h : (1 + s) / 2 * (1 - (1 + s) / 2) = (1 : V) := by grind
  exact ⟨h, sextic_of h (by grind)⟩

end Lambda

section Roots

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem pow_pos' {x : R} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by rw [Semiring.pow_zero]; grind
  | n + 1 => by rw [Semiring.pow_succ]; exact OrderedRing.mul_pos (pow_pos' hx n) hx

theorem pow_lt_pow' {x y : R} (hx : 0 < x) (hxy : x < y) : ∀ n : Nat, x ^ (n + 1) < y ^ (n + 1)
  | 0 => by rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.pow_succ, Semiring.pow_zero]; grind
  | n + 1 => by
    have h1 := OrderedRing.mul_lt_mul_of_pos_right (pow_lt_pow' hx hxy n) hx
    have h2 := OrderedRing.mul_lt_mul_of_pos_left hxy (pow_pos' (Preorder.lt_trans hx hxy) (n + 1))
    rw [Semiring.pow_succ x (n + 1), Semiring.pow_succ y (n + 1)]
    exact Preorder.lt_trans h1 h2

/-- positive `(n+1)`-th roots are unique -/
theorem pos_pow_inj {x y : R} (hx : 0 < x) (hy : 0 < y) (n : Nat) (h : x ^ (n + 1) = y ^ (n + 1)) : x = y := by
  by_cases h1 : x < y
  · have := pow_lt_pow' hx h1 n; rw [h] at this; exact absurd this (Preorder.lt_irrefl _)
  · by_cases h2 : y < x
    · have := pow_lt_pow' hy h2 n; rw [h] at this; exact absurd this (Preorder.lt_irrefl _)
    · grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cancel_left' {k x y : R} (hk : k ≠ 0) (h : k * x = k * y) : x = y := by
  have ex : x = k * x * k⁻¹ := by
    rw [CommSemiring.mul_comm k x, Semiring.mul_assoc, Field.mul_inv_cancel hk, Semiring.mul_one]
  have ey : y = k * y * k⁻¹ := by
    rw [CommSemiring.mul_comm k y, Semiring.mul_assoc, Field.mul_inv_cancel hk, Semiring.mul_one]
  rw [ex, ey, h]

end Roots

section Periods

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- **The inputs of P7.** `θ = θ₃(√-7)`, `η = η(√-7)`, `N = |η(z₇)|²`, `N' = |η(z')|²`, `M' = |θ₃(z')|²`,
`a = (Im z₇)^{1/2}`, `b = (Im z')^{1/2}`, `q = 7^{1/4}`, `s7 = √7`, `s2 = √2`, and `Ω = Ω₇`. -/
structure P7Hyp (R : Type) [Field R] [LE R] [LT R] where
  s2 : R
  s7 : R
  q : R
  a : R
  b : R
  θ : R
  η : R
  N : R
  N' : R
  M' : R
  Ω : R
  s2_pos : 0 < s2
  s7_pos : 0 < s7
  q_pos : 0 < q
  a_pos : 0 < a
  b_pos : 0 < b
  θ_pos : 0 < θ
  η_pos : 0 < η
  N'_pos : 0 < N'
  M'_pos : 0 < M'
  s2_sq : s2 * s2 = 2
  s7_sq : s7 * s7 = 7
  q_sq : q * q = s7
  a_sq : a * a = s7 / 2
  b_sq : b * b = s7 / 4
  /-- Jacobi at `√-7`: `16 η¹² = θ₃¹² λ(1 - λ)` -/
  jacobi : 16 * η ^ 12 = θ ^ 12 * ((1 / 2 - 3 * s7 / 16) * (1 - (1 / 2 - 3 * s7 / 16)))
  /-- `θ₃(τ) η(τ) = e^{-πi/12} η((τ+1)/2)²` at `τ = √-7`, where `(τ+1)/2 = z₇`, in modulus -/
  eta2 : θ * η = N
  /-- Chowla–Selberg: `Ω₇ = 7^{1/4} |η(z₇)|²` -/
  cs : Ω = q * N
  /-- `Im(τ)^{1/2} |η(τ)|²` is the same at `z₇` and `z' = 1 - 1/z₇` -/
  inv : a * N = b * N'
  /-- Jacobi at `z'`, in modulus, with `λ(1 - λ) = 16` there (`lam_zprime`) -/
  jacobi' : 16 * N' ^ 6 = M' ^ 6 * 16

theorem P7Hyp.theta_eta (P : P7Hyp R) : P.θ = 2 * P.η := by
  have hl := (lam_sqrt7 P.s7_sq).1
  have j := P.jacobi
  rw [hl] at j
  have hη := P.η_pos
  apply pos_pow_inj P.θ_pos (OrderedRing.mul_pos (by grind) hη) 11
  rw [CommSemiring.mul_pow]; grind

/-- **P7**, `θ₃(√-7)² = 2Ω/7^{1/4}` -/
theorem P7Hyp.theta_sq (P : P7Hyp R) : P.θ * P.θ * P.q = 2 * P.Ω := by
  have := P.theta_eta; have := P.eta2; have := P.cs; grind

/-- **P7**, `η(√-7)⁶ = θ₃(√-7)⁶/64`, as `8 η³ = θ₃³` -/
theorem P7Hyp.eta_cube (P : P7Hyp R) : 8 * P.η ^ 3 = P.θ ^ 3 := by
  rw [P.theta_eta, CommSemiring.mul_pow]; grind

/-- **P7**, `|η(z')|² = √2 Ω/7^{1/4}` -/
theorem P7Hyp.zprime (P : P7Hyp R) : P.N' * P.q = P.s2 * P.Ω := by
  have ha : P.a = P.s2 * P.b := by
    apply pos_pow_inj P.a_pos (OrderedRing.mul_pos P.s2_pos P.b_pos) 1
    have := P.a_sq; have := P.b_sq; have := P.s2_sq; grind
  have hb := P.b_pos
  have hi := P.inv
  rw [ha] at hi
  have e : P.N' = P.s2 * P.N := by
    have h' : P.b * (P.s2 * P.N) = P.b * P.N' := by grind
    have hb0 : P.b ≠ 0 := by grind
    exact (cancel_left' hb0 h').symm
  rw [e, P.cs]; grind

/-- **P7**, `|θ₃(z')| = |η(z')|` -/
theorem P7Hyp.ztheta (P : P7Hyp R) : P.M' = P.N' :=
  pos_pow_inj P.M'_pos P.N'_pos 5 (by have := P.jacobi'; grind)

/-- **The inputs of P4.** `θ = θ₃(i)`, `θ₂ = θ₂(i)`, `θ₄ = θ₄(i)`, `η = η(i)`, `c = π^{1/4}`, `G = Γ(1/4)`, `s2 = √2`,
and `Ω = Γ(1/4)²/(2√(2π))`. -/
structure P4Hyp (R : Type) [Field R] [LE R] [LT R] where
  s2 : R
  c : R
  pi : R
  G : R
  θ : R
  θ2 : R
  θ4 : R
  η : R
  Ω : R
  s2_pos : 0 < s2
  c_pos : 0 < c
  θ_pos : 0 < θ
  θ4_pos : 0 < θ4
  η_pos : 0 < η
  s2_sq : s2 * s2 = 2
  c_four : c * c * (c * c) = pi
  /-- Jacobi: `θ₃⁴ = θ₂⁴ + θ₄⁴` -/
  jacobi_sum : θ ^ 4 = θ2 ^ 4 + θ4 ^ 4
  /-- `λ(i) = 1/2` (`lam_i`) -/
  lam : 2 * θ2 ^ 4 = θ ^ 4
  /-- Jacobi: `16 η¹² = θ₃¹² λ(1 - λ)` -/
  jacobi : 16 * η ^ 12 = θ ^ 12 * (1 / 2 * (1 - 1 / 2))
  /-- Chowla–Selberg: `η(i) = Γ(1/4)/(2π^{3/4})` -/
  cs_eta : 2 * c ^ 3 * η = G
  /-- the real period of `y² = x³ - x`: `Ω = Γ(1/4)²/(2√(2π))` -/
  cs_Ω : 2 * s2 * c ^ 2 * Ω = G ^ 2

/-- **P4**, `θ₄(i)⁴ = θ₃(i)⁴/2`, as `θ₄(i)² √2 = θ₃(i)²` -/
theorem P4Hyp.theta4 (P : P4Hyp R) : P.θ4 ^ 2 * P.s2 = P.θ ^ 2 := by
  apply pos_pow_inj (OrderedRing.mul_pos (pow_pos' P.θ4_pos 2) P.s2_pos) (pow_pos' P.θ_pos 2) 1
  have := P.jacobi_sum; have := P.lam; have := P.s2_sq; grind

/-- **P4**, `η(i)³ = θ₃(i)³/(2√2)` -/
theorem P4Hyp.eta_cube (P : P4Hyp R) : 2 * P.s2 * P.η ^ 3 = P.θ ^ 3 := by
  apply pos_pow_inj (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) P.s2_pos) (pow_pos' P.η_pos 3))
    (pow_pos' P.θ_pos 3) 3
  have := P.jacobi; have := P.s2_sq
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow]; grind

/-- **P4**, `Ω = π θ₃(i)²/√2` -/
theorem P4Hyp.omega (P : P4Hyp R) : P.Ω * P.s2 = P.pi * P.θ ^ 2 := by
  have h2 : P.θ ^ 2 = 2 * P.η ^ 2 := by
    apply pos_pow_inj (pow_pos' P.θ_pos 2) (OrderedRing.mul_pos (by grind) (pow_pos' P.η_pos 2)) 5
    have := P.jacobi; rw [CommSemiring.mul_pow]; grind
  have hc := P.c_pos
  have hs := P.s2_pos
  have e := P.cs_Ω
  rw [← P.cs_eta] at e
  have hc0 : P.c ≠ 0 := by grind
  have hs0 : P.s2 ≠ 0 := by grind
  rw [h2, ← P.c_four]
  have e' : 2 * P.s2 * P.c ^ 2 * (P.Ω * P.s2) = 2 * P.s2 * P.c ^ 2 * (P.c * P.c * (P.c * P.c) * (2 * P.η ^ 2)) := by
    have : 2 * P.s2 * P.c ^ 2 * (P.Ω * P.s2) = P.s2 * (2 * P.s2 * P.c ^ 2 * P.Ω) := by grind
    rw [this, e]; grind
  have hk : 2 * P.s2 * P.c ^ 2 ≠ 0 := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos (by grind : (0 : R) < 2) hs) (pow_pos' hc 2); grind
  exact cancel_left' hk e'

/-- **The inputs of P3.** `θ = θ₃(√-3)`, `η = η(√-3)`, `N = |η(z₃)|²`, `M = |θ₃(z₃)|²`, `s3 = √3`, `q3 = 3^{1/4}`,
`c = 2^{2/3}`, `G = Γ(1/3)`, and `Ω` the real period of `y² = x³ + 1`. -/
structure P3Hyp (R : Type) [Field R] [LE R] [LT R] where
  s3 : R
  q3 : R
  c : R
  pi : R
  G : R
  θ : R
  η : R
  N : R
  M : R
  Ω : R
  s3_pos : 0 < s3
  q3_pos : 0 < q3
  c_pos : 0 < c
  pi_pos : 0 < pi
  θ_pos : 0 < θ
  η_pos : 0 < η
  M_pos : 0 < M
  s3_sq : s3 * s3 = 3
  q3_sq : q3 * q3 = s3
  c_cube : c * c * c = 4
  /-- Jacobi at `√-3`: `16 η¹² = θ₃¹² λ(1 - λ)` -/
  jacobi : 16 * η ^ 12 = θ ^ 12 * ((2 - s3) / 4 * (1 - (2 - s3) / 4))
  /-- `θ₃(τ) η(τ) = e^{-πi/12} η((τ+1)/2)²` at `τ = √-3`, where `(τ+1)/2 = z₃`, in modulus -/
  eta2 : θ * η = N
  /-- Chowla–Selberg: `|η(z₃)| = 3^{1/8} Γ(1/3)^{3/2}/(2π)` -/
  cs_eta : 4 * pi ^ 2 * N = q3 * G ^ 3
  /-- the real period of `y² = x³ + 1`: `Ω = √3 Γ(1/3)³/(2^{4/3} π)` -/
  cs_Ω : 4 * pi * Ω = c * s3 * G ^ 3
  /-- Jacobi at `z₃`, in modulus, with `λ(1 - λ) = 1` there (`lam_z3`) -/
  jacobi' : 16 * N ^ 6 = M ^ 6 * 1

/-- **P3**, `θ₃(√-3)⁶ = 16 η(√-3)⁶`, as `4 η³ = θ₃³` -/
theorem P3Hyp.eta_cube (P : P3Hyp R) : 4 * P.η ^ 3 = P.θ ^ 3 := by
  have hl := (lam_sqrt3 P.s3_sq).1
  have j := P.jacobi
  rw [hl] at j
  apply pos_pow_inj (OrderedRing.mul_pos (by grind) (pow_pos' P.η_pos 3)) (pow_pos' P.θ_pos 3) 3
  rw [CommSemiring.mul_pow]; grind

theorem P3Hyp.theta_eq (P : P3Hyp R) : P.θ = P.c * P.η := by
  apply pos_pow_inj P.θ_pos (OrderedRing.mul_pos P.c_pos P.η_pos) 2
  have := P.eta_cube; have := P.c_cube
  rw [CommSemiring.mul_pow]; grind

/-- **P3**, `|θ₃(z₃)| = θ₃(√-3)` -/
theorem P3Hyp.modulus (P : P3Hyp R) : P.M = P.θ ^ 2 := by
  have e : P.θ ^ 2 = P.c * P.N := by rw [← P.eta2, P.theta_eq]; grind
  rw [e]
  have hN : 0 < P.N := by rw [← P.eta2]; exact OrderedRing.mul_pos P.θ_pos P.η_pos
  apply pos_pow_inj P.M_pos (OrderedRing.mul_pos P.c_pos hN) 5
  have := P.jacobi'; have := P.c_cube
  rw [CommSemiring.mul_pow]; grind

/-- **P3**, `Ω = 3^{1/4} π θ₃(√-3)²` -/
theorem P3Hyp.omega (P : P3Hyp R) : P.Ω = P.q3 * P.pi * P.θ ^ 2 := by
  have e : P.θ ^ 2 = P.c * P.N := by rw [← P.eta2, P.theta_eq]; grind
  rw [e]
  have hp := P.pi_pos
  have hp0 : P.pi ≠ 0 := by grind
  have h1 := P.cs_eta
  have h2 := P.cs_Ω
  have h3 := P.q3_sq
  have k : 4 * P.pi * P.Ω = 4 * P.pi * (P.q3 * P.pi * (P.c * P.N)) := by
    rw [h2]
    have : 4 * P.pi * (P.q3 * P.pi * (P.c * P.N)) = P.q3 * P.c * (4 * P.pi ^ 2 * P.N) := by grind
    rw [this, h1]; grind
  have k4 : 4 * P.pi ≠ 0 := by have := OrderedRing.mul_pos (by grind : (0 : R) < 4) hp; grind
  exact cancel_left' k4 k

end Periods

end ThetaLaws.Ternary.Rvz
