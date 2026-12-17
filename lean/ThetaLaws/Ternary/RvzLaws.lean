import ThetaLaws.Ternary.RvzP

/-!
# The laws (41)–(44) of `rvz-twists.md`, from Theorem F

Over an ordered field `R` standing for `ℝ`. Each law takes `theoremF` at its row, with Lemma B's `S_θ = κ L` as `hB`,
the row's square roots `√D`, `√D'` and `√(2y)` named, Lemma H squared as `hH`, `T_f` by its definition, and Lemma P.

The identities `id*` carry the constants. Both sides are products of powers whose exponents are linear in `m`, so
`geom` proves each from its value at `m = 0` and one common ratio from `m` to `m + 1`.
-/

namespace ThetaLaws.Ternary.Rvz

open Lean.Grind Std

section Identities

variable {V : Type} [Field V] [IsCharP V 0]

omit [IsCharP V 0] in
/-- two sequences with the same start and the same ratio agree -/
theorem geom {F G : Nat → V} {r : V} (h0 : F 0 = G 0) (hF : ∀ n, F (n + 1) = F n * r)
    (hG : ∀ n, G (n + 1) = G n * r) : ∀ m, F m = G m
  | 0 => h0
  | n + 1 => by rw [hF, hG, geom h0 hF hG n]

omit [IsCharP V 0] in
theorem inv_mul' (a b : V) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · rw [ha]; grind
  · by_cases hb : b = 0
    · rw [hb]; grind
    · grind

omit [IsCharP V 0] in
theorem inv_pow' (a : V) : ∀ n : Nat, (a ^ n)⁻¹ = a⁻¹ ^ n
  | 0 => by grind
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, inv_mul', inv_pow' a n]

omit [IsCharP V 0] in
theorem mul_ne {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have : a * b * (b⁻¹ * a⁻¹) = 1 := by
    rw [Semiring.mul_assoc, ← Semiring.mul_assoc b, Field.mul_inv_cancel hb, Semiring.one_mul, Field.mul_inv_cancel ha]
  rw [h, Semiring.zero_mul] at this
  exact Field.zero_ne_one this

/-- one step of `geom`: inverses pushed into powers, and each `x ^ (a n + b)` split as `x ^ (a n) * x ^ b` -/
macro "geom_step" : tactic => `(tactic| (
  intro n
  simp only [Field.div_eq_mul_inv, inv_mul', inv_pow', Nat.mul_add, Nat.mul_one, Semiring.pow_add]
  grind))

/-- the constants of (41) -/
theorem id41 {pi s2 s7 q Ω θ fact T : V} (hs2 : s2 * s2 = 2) (hq : q * q = s7) (hs7 : s7 * s7 = 7)
    (h2 : s2 ≠ 0) (h7 : s7 ≠ 0) (hf : fact ≠ 0) (hθ : θ * θ * q = 2 * Ω) :
    ∀ m : Nat, 4 * pi * (s2 * q) / (2 * s7 * fact * 4) * (pi * (2 * s7) / (2 * 1)) ^ (2 * m) *
        (64 ^ m * (T * θ ^ (4 * m + 1) * (T * θ ^ (4 * m + 1)))) =
      (2 * pi / s7) ^ (2 * m + 1) * Ω ^ (4 * m + 1) / (s2 * fact) * ((16 * s7) ^ m * T) ^ 2 := by
  have h8 : θ ^ 8 * 7 = 16 * Ω ^ 4 := by grind
  apply geom (r := 1024 * pi ^ 2 * Ω ^ 4)
  · grind
  · geom_step
  · geom_step

/-- the constants of (44), second line -/
theorem id44b {pi s2 s7 q Ω θ η3 fact T : V} (hs2 : s2 * s2 = 2) (hq : q * q = s7) (hs7 : s7 * s7 = 7)
    (h2 : s2 ≠ 0) (h7 : s7 ≠ 0) (hq0 : q ≠ 0) (hf : fact ≠ 0) (hθ : θ * θ * q = 2 * Ω) (hη : 8 * η3 = θ ^ 3) :
    ∀ m : Nat, 4 * pi * (s2 * q) / (2 * s7 * fact * 4) * (pi * (2 * s7) / (2 * 1)) ^ (2 * m + 1) *
        (4 * 64 ^ m * (T * η3 * θ ^ (4 * m) * (T * η3 * θ ^ (4 * m)))) =
      (2 * pi / s7) ^ (2 * m + 2) * Ω ^ (4 * m + 3) / fact * (s2 * s7 * ((128 * s7) ^ m * T) ^ 2 / (16 * 64 ^ m)) := by
  have h8 : θ ^ 8 * 7 = 16 * Ω ^ 4 := by grind
  have h6 : θ ^ 6 * (q * s7) = 8 * Ω ^ 3 := by grind
  have hη2 : 64 * η3 ^ 2 = θ ^ 6 := by grind
  apply geom (r := 1024 * pi ^ 2 * Ω ^ 4)
  · grind
  · geom_step
  · geom_step

/-- the constants of (44), first line, at `z'`, with `|T|²` as `Tsq` and `Z_4(m)² = 448^m |T|²` -/
theorem id44a {pi s2 s7 q Ω N fact Tsq : V} (hs2 : s2 * s2 = 2) (hq : q * q = s7) (hs7 : s7 * s7 = 7)
    (h2 : s2 ≠ 0) (h7 : s7 ≠ 0) (hq0 : q ≠ 0) (hf : fact ≠ 0) (hN : N * q = s2 * Ω) :
    ∀ m : Nat, 4 * pi * (q / s2) / (2 * s7 * fact * 4) * (pi * s7 / (2 * 2)) ^ (2 * m + 1) *
        (4 * 64 ^ m * (Tsq * N ^ 3 * N ^ (4 * m))) =
      (2 * pi / s7) ^ (2 * m + 2) * Ω ^ (4 * m + 3) / fact * (s7 * (448 ^ m * Tsq) / (4 * 16 ^ m)) := by
  have h4 : N ^ 4 * 7 = 4 * Ω ^ 4 := by grind
  have h3 : N ^ 3 * (q * s7) = 2 * s2 * Ω ^ 3 := by grind
  apply geom (r := 16 * pi ^ 2 * Ω ^ 4)
  · grind
  · geom_step
  · geom_step

/-- the constants of (43), first line: `Y_1(4n+1) = 4^{n-1} d(n)²` -/
theorem id43a {pi s2 Ω θ fact T : V} (hs2 : s2 * s2 = 2) (hp : pi ≠ 0) (hΩ : Ω ≠ 0) (hf : fact ≠ 0)
    (hθ : Ω * s2 = pi * θ ^ 2) :
    ∀ n : Nat, fact * pi ^ (4 * n) / Ω ^ (8 * n + 1) *
        (4 * pi * s2 / (4 * 2 * fact * 4) * (pi * 2 / (2 * 1)) ^ (4 * n) *
          (64 ^ (2 * n) * (T * θ ^ (8 * n + 1) * (T * θ ^ (8 * n + 1))))) =
      4 ^ n / 4 * (2 ^ (7 * n) * T) ^ 2 := by
  have h16 : pi ^ 8 * θ ^ 16 = 16 * Ω ^ 8 := by grind
  apply geom (r := 65536)
  · grind
  · geom_step
  · geom_step

/-- the constants of (43), second line: `Y_1(4n+2) = 4^{n-1} d'(n)²` -/
theorem id43b {pi s2 Ω θ η3 fact T : V} (hs2 : s2 * s2 = 2) (hp : pi ≠ 0) (hΩ : Ω ≠ 0) (hf : fact ≠ 0)
    (hθ : Ω * s2 = pi * θ ^ 2) (hη : 2 * s2 * η3 = θ ^ 3) :
    ∀ n : Nat, fact * pi ^ (4 * n + 1) / Ω ^ (8 * n + 3) *
        (4 * pi * s2 / (4 * 2 * fact * 4) * (pi * 2 / (2 * 1)) ^ (4 * n + 1) *
          (4 * 64 ^ (2 * n) * (T * η3 * θ ^ (8 * n) * (T * η3 * θ ^ (8 * n))))) =
      4 ^ n / 4 * (2 ^ (7 * n) * T) ^ 2 := by
  have h16 : pi ^ 8 * θ ^ 16 = 16 * Ω ^ 8 := by grind
  have h6 : pi ^ 3 * θ ^ 6 = 2 * s2 * Ω ^ 3 := by grind
  have hη2 : 8 * η3 ^ 2 = θ ^ 6 := by grind
  have h3 : pi ^ 3 * η3 ^ 2 * s2 * (Ω ^ 3)⁻¹ = 1 / 2 := by
    have : Ω ^ 3 ≠ 0 := pow_ne hΩ 3
    grind
  apply geom (r := 65536)
  · show fact * pi ^ 1 / Ω ^ 3 * (4 * pi * s2 / (4 * 2 * fact * 4) * (pi * 2 / (2 * 1)) ^ 1 *
      (4 * 64 ^ 0 * (T * η3 * θ ^ 0 * (T * η3 * θ ^ 0)))) = 4 ^ 0 / 4 * (2 ^ 0 * T) ^ 2
    grind
  · geom_step
  · geom_step

/-- the constants of (43), third line: `Y_8(2m+1) = e(m)²/(2√2)` -/
theorem id43c {pi s2 Ω θ θ4 fact T : V} (hs2 : s2 * s2 = 2) (hp : pi ≠ 0) (hΩ : Ω ≠ 0) (hf : fact ≠ 0)
    (hθ : Ω * s2 = pi * θ ^ 2) (h4 : θ4 ^ 2 * s2 = θ ^ 2) :
    ∀ m : Nat, fact * pi ^ (2 * m) / Ω ^ (4 * m + 1) *
        (4 * pi * s2 / (4 * 2 * fact * 2) * (pi * 2 / (2 * 1)) ^ (2 * m) *
          (64 ^ m * (T * θ4 * θ ^ (4 * m) * (T * θ4 * θ ^ (4 * m))))) =
      (16 ^ m * T) ^ 2 / (2 * s2) := by
  have h8 : pi ^ 4 * θ ^ 8 = 4 * Ω ^ 4 := by grind
  apply geom (r := 256)
  · grind
  · geom_step
  · geom_step

/-- the constants of (42), `X_{-4}(2m+1) = v(m)²/(2 · 4^m)` at `z₃`, with `M = |θ₃(z₃)|²` and `v(m)² = 192^m |T|²` -/
theorem id42a {pi s3 q3 Ω M fact Tsq : V} (hs3 : s3 * s3 = 3) (hq : q3 * q3 = s3) (hp : pi ≠ 0) (h3 : s3 ≠ 0)
    (hq0 : q3 ≠ 0) (hΩ : Ω ≠ 0) (hf : fact ≠ 0) (hM : Ω = q3 * pi * M) :
    ∀ m : Nat, fact * (pi / s3) ^ (2 * m) * s3 ^ (4 * m + 1) / Ω ^ (4 * m + 1) *
        (4 * pi * q3 / (6 * s3 * fact * (4 / 3)) * (pi * s3 / (2 * 1)) ^ (2 * m) * (64 ^ m * (Tsq * M ^ (4 * m + 1)))) =
      192 ^ m * Tsq / (2 * 4 ^ m) := by
  have h4 : 3 * pi ^ 4 * M ^ 4 = Ω ^ 4 := by grind
  apply geom (r := 48)
  · grind
  · geom_step
  · geom_step

/-- the constants of (42), `X_{-8}(2m+1) = s(m)²/4^m` -/
theorem id42b {pi s2 s3 q3 Ω θ fact T : V} (hs2 : s2 * s2 = 2) (hs3 : s3 * s3 = 3) (hq : q3 * q3 = s3)
    (hp : pi ≠ 0) (h3 : s3 ≠ 0) (hq0 : q3 ≠ 0) (hΩ : Ω ≠ 0) (hf : fact ≠ 0) (hθ : Ω = q3 * pi * θ ^ 2) :
    ∀ m : Nat, fact * (pi / s3) ^ (2 * m) * (s2 * s3) ^ (4 * m + 1) / Ω ^ (4 * m + 1) *
        (4 * pi * (s2 * q3) / (6 * s3 * fact * (4 / 3)) * (pi * (2 * s3) / (2 * 1)) ^ (2 * m) *
          (64 ^ m * (T * θ ^ (4 * m + 1) * (T * θ ^ (4 * m + 1))))) =
      ((32 * s3) ^ m * T) ^ 2 / 4 ^ m := by
  have h8 : 3 * pi ^ 4 * θ ^ 8 = Ω ^ 4 := by grind
  apply geom (r := 768)
  · grind
  · geom_step
  · geom_step

/-- the constants of (42), `X_8(2m+2) = u(m)²/(6 · 36^m)` -/
theorem id42c {pi s2 s3 q3 Ω θ η3 fact T : V} (hs2 : s2 * s2 = 2) (hs3 : s3 * s3 = 3) (hq : q3 * q3 = s3)
    (hp : pi ≠ 0) (h3 : s3 ≠ 0) (hq0 : q3 ≠ 0) (hΩ : Ω ≠ 0) (hf : fact ≠ 0) (hθ : Ω = q3 * pi * θ ^ 2)
    (hη : 4 * η3 = θ ^ 3) :
    ∀ m : Nat, fact * (pi / s3) ^ (2 * m + 1) * s2 ^ (4 * m + 3) / Ω ^ (4 * m + 3) *
        (4 * pi * (s2 * q3) / (6 * s3 * fact * (4 / 3)) * (pi * (2 * s3) / (2 * 1)) ^ (2 * m + 1) *
          (4 * 64 ^ m * (T * η3 * θ ^ (4 * m) * (T * η3 * θ ^ (4 * m))))) =
      ((32 * s3) ^ m * T) ^ 2 / (6 * 36 ^ m) := by
  have h8 : 3 * pi ^ 4 * θ ^ 8 = Ω ^ 4 := by grind
  have h6 : q3 * s3 * pi ^ 3 * θ ^ 6 = Ω ^ 3 := by grind
  have hη2 : 16 * η3 ^ 2 = θ ^ 6 := by grind
  have h3' : q3 * pi ^ 3 * η3 ^ 2 * (Ω ^ 3)⁻¹ = 1 / (16 * s3) := by
    have : Ω ^ 3 ≠ 0 := pow_ne hΩ 3
    grind
  have k1 : 6 * s3 * fact * (4 / 3) ≠ 0 := mul_ne (mul_ne (mul_ne (by grind) h3) hf) (by grind)
  have k2 : Ω ^ 3 ≠ 0 := pow_ne hΩ 3
  have k3 : 16 * s3 ≠ 0 := mul_ne (by grind) h3
  apply geom (r := 256 / 3)
  · show fact * (pi / s3) ^ 1 * s2 ^ 3 / Ω ^ 3 * (4 * pi * (s2 * q3) / (6 * s3 * fact * (4 / 3)) *
      (pi * (2 * s3) / (2 * 1)) ^ 1 * (4 * 64 ^ 0 * (T * η3 * θ ^ 0 * (T * η3 * θ ^ 0)))) =
      ((32 * s3) ^ 0 * T) ^ 2 / (6 * 36 ^ 0)
    grind
  · geom_step
  · geom_step

/-- the constants of (42) at `χ = 1`: `g(h) ḡ(h)/(6 · 36^h) = ε X_1(2h+1)`, with `t = θ₂ θ₄` at `√-3` -/
theorem id42one {pi s2 s3 q3 Ω θ t ε fact Tg Tgb : V} (hs2 : s2 * s2 = 2) (hs3 : s3 * s3 = 3) (hq : q3 * q3 = s3)
    (hp : pi ≠ 0) (h3 : s3 ≠ 0) (hq0 : q3 ≠ 0) (hΩ : Ω ≠ 0) (hf : fact ≠ 0) (hθ : Ω = q3 * pi * θ ^ 2)
    (ht : 2 * t = θ ^ 2) (hε : ε * ε = 1) :
    ∀ h : Nat, (16 * s3) ^ h * Tg * ((16 * s3) ^ h * Tgb) / (6 * 36 ^ h) =
      ε * (fact * (pi / s3) ^ (2 * h) / Ω ^ (4 * h + 1) *
        (4 * pi * (s2 * q3) / (6 * s3 * fact * 4) * (pi * (2 * s3) / (2 * 1)) ^ (2 * h) *
          (64 ^ h * (ε * s2 * s3 * (Tg * Tgb * t * θ ^ (8 * h)))))) := by
  have h8 : 3 * pi ^ 4 * θ ^ 8 = Ω ^ 4 := by grind
  have k1 : 6 * s3 * fact * 4 ≠ 0 := mul_ne (mul_ne (mul_ne (by grind) h3) hf) (by grind)
  apply geom (r := 64 / 3)
  · show (16 * s3) ^ 0 * Tg * ((16 * s3) ^ 0 * Tgb) / (6 * 36 ^ 0) =
      ε * (fact * (pi / s3) ^ 0 / Ω ^ 1 * (4 * pi * (s2 * q3) / (6 * s3 * fact * 4) * (pi * (2 * s3) / (2 * 1)) ^ 0 *
        (64 ^ 0 * (ε * s2 * s3 * (Tg * Tgb * t * θ ^ 0)))))
    grind
  · geom_step
  · geom_step

end Identities

section Laws

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem ne_of_pos' {x : R} (h : 0 < x) : x ≠ 0 := by grind

/-- **(41)**: `L(ψ^{2k-1} ⊗ (8/·), k) = (2π/√7)^k Ω^{2k-1}/(√2 (k-1)!) C(k)²`, `k = 2m + 1`, `C(k) = (16√7)^m T_{θ₃}(√-7)`.
`H` is Theorem F's row, `hB` Lemma B (`lemmaB_41`), `hH` Lemma H squared, with `d = ∂^m θ₃(√-7)`. -/
theorem law41 (P : P7Hyp R) {m : Nat} {Sθ L d T : R} (H : FHyp R (2 * m) 1 28 2 Sθ) (hB : Sθ = 4 * L)
    (hsD : H.sD = P.s7) (hs2y : H.s2y = P.s2 * P.q) (hsD' : H.sD' = 2 * P.s7)
    (hH : H.T = 64 ^ m * (d * d)) (hd : d = T * P.θ ^ (4 * m + 1)) :
    L = (2 * H.pi / P.s7) ^ (2 * m + 1) * P.Ω ^ (4 * m + 1) / (P.s2 * H.fact) * ((16 * P.s7) ^ m * T) ^ 2 := by
  have hF := theoremF H (Field.zero_ne_one.symm) two_ne four_ne hB
  rw [hF, hsD, hs2y, hsD', hH, hd]
  exact id41 P.s2_sq P.q_sq P.s7_sq (ne_of_pos' P.s2_pos) (ne_of_pos' P.s7_pos) H.hfact P.theta_sq m

/-- **(44), first line**: `L(ψ^{2k-1} ⊗ (-4/·), k) = (2π/√7)^k Ω^{2k-1}/(k-1)! · √7 Z₄(m)²/(4 · 16^m)`, `k = 2m + 2`.
At `z' = (3 + √-7)/4`: `esq = |∂^m η³(z')|² = |T|² |η(z')|⁶ |θ₃(z')|^{8m}`, and `Z₄(m)² = 448^m |T|²`, as `Z₄(m)` is
real. -/
theorem law44a (P : P7Hyp R) {m : Nat} {Sθ L esq Tsq Z : R} (H : FHyp R (2 * m + 1) 2 7 2 Sθ) (hB : Sθ = 4 * L)
    (hsD : H.sD = P.s7) (hs2y : H.s2y = P.q / P.s2) (hsD' : H.sD' = P.s7)
    (hH : H.T = 4 * 64 ^ m * esq) (he : esq = Tsq * P.N' ^ 3 * P.M' ^ (4 * m)) (hZ : Z ^ 2 = 448 ^ m * Tsq) :
    L = (2 * H.pi / P.s7) ^ (2 * m + 2) * P.Ω ^ (4 * m + 3) / H.fact * (P.s7 * Z ^ 2 / (4 * 16 ^ m)) := by
  have hF := theoremF H two_ne two_ne four_ne hB
  rw [hF, hsD, hs2y, hsD', hH, he, P.ztheta, hZ]
  exact id44a P.s2_sq P.q_sq P.s7_sq (ne_of_pos' P.s2_pos) (ne_of_pos' P.s7_pos) (ne_of_pos' P.q_pos) H.hfact
    P.zprime m

/-- **(44), second line**: `L(ψ^{2k-1} ⊗ (-8/·), k) = (2π/√7)^k Ω^{2k-1}/(k-1)! · √14 Z₈(m)²/(16 · 64^m)`,
`k = 2m + 2`, `Z₈(m) = (128√7)^m T_{η³}(√-7)`, with `e = ∂^m η³(√-7)`. -/
theorem law44b (P : P7Hyp R) {m : Nat} {Sθ L e T : R} (H : FHyp R (2 * m + 1) 1 28 2 Sθ) (hB : Sθ = 4 * L)
    (hsD : H.sD = P.s7) (hs2y : H.s2y = P.s2 * P.q) (hsD' : H.sD' = 2 * P.s7)
    (hH : H.T = 4 * 64 ^ m * (e * e)) (he : e = T * P.η ^ 3 * P.θ ^ (4 * m)) :
    L = (2 * H.pi / P.s7) ^ (2 * m + 2) * P.Ω ^ (4 * m + 3) / H.fact *
      (P.s2 * P.s7 * ((128 * P.s7) ^ m * T) ^ 2 / (16 * 64 ^ m)) := by
  have hF := theoremF H (Field.zero_ne_one.symm) two_ne four_ne hB
  rw [hF, hsD, hs2y, hsD', hH, he]
  exact id44b P.s2_sq P.q_sq P.s7_sq (ne_of_pos' P.s2_pos) (ne_of_pos' P.s7_pos) (ne_of_pos' P.q_pos) H.hfact
    P.theta_sq P.eta_cube m

theorem P4Hyp.pi_ne (P : P4Hyp R) : P.pi ≠ 0 := by
  have := P.c_pos; have := OrderedRing.mul_pos (OrderedRing.mul_pos this this) (OrderedRing.mul_pos this this)
  rw [P.c_four] at this; exact ne_of_pos' this

theorem P4Hyp.Ω_ne (P : P4Hyp R) : P.Ω ≠ 0 := by
  intro h
  have e := P.omega
  rw [h, Semiring.zero_mul] at e
  exact mul_ne P.pi_ne (pow_ne (ne_of_pos' P.θ_pos) 2) e.symm

/-- **(43), first line**: `Y_1(4n+1) = 4^{n-1} d(n)²`, `Y_χ(k) = (k-1)! π^{k-1} L/Ω^{2k-1}`, `d(n) = 2^{7n} T_{θ₃}(i)` at
`m = 2n`, with `d = ∂^m θ₃(i)`. -/
theorem law43a (P : P4Hyp R) {n : Nat} {Sθ L d T : R} (H : FHyp R (4 * n) 1 4 4 Sθ) (hB : Sθ = 4 * L)
    (hpi : H.pi = P.pi) (hsD : H.sD = 2) (hs2y : H.s2y = P.s2) (hsD' : H.sD' = 2)
    (hH : H.T = 64 ^ (2 * n) * (d * d)) (hd : d = T * P.θ ^ (8 * n + 1)) :
    H.fact * H.pi ^ (4 * n) / P.Ω ^ (8 * n + 1) * L = 4 ^ n / 4 * (2 ^ (7 * n) * T) ^ 2 := by
  have hF := theoremF H (Field.zero_ne_one.symm) four_ne four_ne hB
  rw [hF, hsD, hs2y, hsD', hH, hd, hpi]
  exact id43a P.s2_sq P.pi_ne P.Ω_ne H.hfact P.omega n

/-- **(43), second line**: `Y_1(4n+2) = 4^{n-1} d'(n)²`, `d'(n) = 2^{7n} T_{η³}(i)` at `m = 2n`, with `e = ∂^m η³(i)`. -/
theorem law43b (P : P4Hyp R) {n : Nat} {Sθ L e T : R} (H : FHyp R (4 * n + 1) 1 4 4 Sθ) (hB : Sθ = 4 * L)
    (hpi : H.pi = P.pi) (hsD : H.sD = 2) (hs2y : H.s2y = P.s2) (hsD' : H.sD' = 2)
    (hH : H.T = 4 * 64 ^ (2 * n) * (e * e)) (he : e = T * P.η ^ 3 * P.θ ^ (8 * n)) :
    H.fact * H.pi ^ (4 * n + 1) / P.Ω ^ (8 * n + 3) * L = 4 ^ n / 4 * (2 ^ (7 * n) * T) ^ 2 := by
  have hF := theoremF H (Field.zero_ne_one.symm) four_ne four_ne hB
  rw [hF, hsD, hs2y, hsD', hH, he, hpi]
  exact id43b P.s2_sq P.pi_ne P.Ω_ne H.hfact P.omega P.eta_cube n

/-- **(43), third line**: `Y_8(2m+1) = e(m)²/(2√2)`, `e(m) = 16^m T_{θ₄}(i)`, with `e = ∂^m θ₄(i)`. -/
theorem law43c (P : P4Hyp R) {m : Nat} {Sθ L e T : R} (H : FHyp R (2 * m) 1 4 4 Sθ) (hB : Sθ = 2 * L)
    (hpi : H.pi = P.pi) (hsD : H.sD = 2) (hs2y : H.s2y = P.s2) (hsD' : H.sD' = 2)
    (hH : H.T = 64 ^ m * (e * e)) (he : e = T * P.θ4 * P.θ ^ (4 * m)) :
    H.fact * H.pi ^ (2 * m) / P.Ω ^ (4 * m + 1) * L = (16 ^ m * T) ^ 2 / (2 * P.s2) := by
  have hF := theoremF H (Field.zero_ne_one.symm) four_ne two_ne hB
  rw [hF, hsD, hs2y, hsD', hH, he, hpi]
  exact id43c P.s2_sq P.pi_ne P.Ω_ne H.hfact P.omega P.theta4 m

theorem P3Hyp.Ω_ne (P : P3Hyp R) : P.Ω ≠ 0 := by
  rw [P.omega]
  exact mul_ne (mul_ne (ne_of_pos' P.q3_pos) (ne_of_pos' P.pi_pos)) (pow_ne (ne_of_pos' P.θ_pos) 2)

/-- **(42), `X_{-4}`**: `X_{-4}(2m+1) = v(m)²/(2 · 4^m)`, `X_χ(k) = (k-1)! (π/√3)^{k-1} s_χ^{2k-1} L/Ω^{2k-1}` with
`s_χ = √3`. At `z₃`: `dsq = |∂^m θ₃(z₃)|² = |T|² |θ₃(z₃)|^{8m+2}`, and `v(m)² = 192^m |T|²`, as `v(m)` is real. -/
theorem law42a (P : P3Hyp R) {m : Nat} {Sθ L dsq Tsq v : R} (H : FHyp R (2 * m) 1 3 6 Sθ) (hB : Sθ = 4 / 3 * L)
    (hpi : H.pi = P.pi) (hsD : H.sD = P.s3) (hs2y : H.s2y = P.q3) (hsD' : H.sD' = P.s3)
    (hH : H.T = 64 ^ m * dsq) (hd : dsq = Tsq * P.M ^ (4 * m + 1)) (hv : v ^ 2 = 192 ^ m * Tsq) :
    H.fact * (H.pi / P.s3) ^ (2 * m) * P.s3 ^ (4 * m + 1) / P.Ω ^ (4 * m + 1) * L = v ^ 2 / (2 * 4 ^ m) := by
  have hF := theoremF H (Field.zero_ne_one.symm) six_ne four_thirds_ne hB
  rw [hF, hsD, hs2y, hsD', hH, hd, hpi, hv]
  have hM : P.Ω = P.q3 * P.pi * P.M := by rw [P.modulus]; exact P.omega
  exact id42a P.s3_sq P.q3_sq (ne_of_pos' P.pi_pos) (ne_of_pos' P.s3_pos) (ne_of_pos' P.q3_pos) P.Ω_ne H.hfact hM m

/-- **(42), `X_{-8}`**: `X_{-8}(2m+1) = s(m)²/4^m`, `s_χ = √6`, `s(m) = (32√3)^m T_{θ₃}(√-3)`, with `d = ∂^m θ₃(√-3)`. -/
theorem law42b (P : P3Hyp R) {m : Nat} {s2 Sθ L d T : R} (hs2 : s2 * s2 = 2)
    (H : FHyp R (2 * m) 1 12 6 Sθ) (hB : Sθ = 4 / 3 * L)
    (hpi : H.pi = P.pi) (hsD : H.sD = P.s3) (hs2y : H.s2y = s2 * P.q3) (hsD' : H.sD' = 2 * P.s3)
    (hH : H.T = 64 ^ m * (d * d)) (hd : d = T * P.θ ^ (4 * m + 1)) :
    H.fact * (H.pi / P.s3) ^ (2 * m) * (s2 * P.s3) ^ (4 * m + 1) / P.Ω ^ (4 * m + 1) * L =
      ((32 * P.s3) ^ m * T) ^ 2 / 4 ^ m := by
  have hF := theoremF H (Field.zero_ne_one.symm) six_ne four_thirds_ne hB
  rw [hF, hsD, hs2y, hsD', hH, hd, hpi]
  exact id42b hs2 P.s3_sq P.q3_sq (ne_of_pos' P.pi_pos) (ne_of_pos' P.s3_pos) (ne_of_pos' P.q3_pos) P.Ω_ne H.hfact
    P.omega m

/-- **(42), `X_8`**: `X_8(2m+2) = u(m)²/(6 · 36^m)`, `s_χ = √2`, `u(m) = (32√3)^m T_{η³}(√-3)`, with
`e = ∂^m η³(√-3)`. -/
theorem law42c (P : P3Hyp R) {m : Nat} {s2 Sθ L e T : R} (hs2 : s2 * s2 = 2)
    (H : FHyp R (2 * m + 1) 1 12 6 Sθ) (hB : Sθ = 4 / 3 * L)
    (hpi : H.pi = P.pi) (hsD : H.sD = P.s3) (hs2y : H.s2y = s2 * P.q3) (hsD' : H.sD' = 2 * P.s3)
    (hH : H.T = 4 * 64 ^ m * (e * e)) (he : e = T * P.η ^ 3 * P.θ ^ (4 * m)) :
    H.fact * (H.pi / P.s3) ^ (2 * m + 1) * s2 ^ (4 * m + 3) / P.Ω ^ (4 * m + 3) * L =
      ((32 * P.s3) ^ m * T) ^ 2 / (6 * 36 ^ m) := by
  have hF := theoremF H (Field.zero_ne_one.symm) six_ne four_thirds_ne hB
  rw [hF, hsD, hs2y, hsD', hH, he, hpi]
  exact id42c hs2 P.s3_sq P.q3_sq (ne_of_pos' P.pi_pos) (ne_of_pos' P.s3_pos) (ne_of_pos' P.q3_pos) P.Ω_ne H.hfact
    P.omega P.eta_cube m

/-- **(42), the zeros**: at `p ≡ 1 (mod 3)` the last row has `κ = 4` (`lemmaB_42d`), and at even `p` Lemma H gives
`θ_{(p)}[1/2; 1/2] = 0`; so `L = 0`. -/
theorem law42_zero {p : Nat} {Sθ L : R} (H : FHyp R p 1 3 6 Sθ) (hB : Sθ = 4 * L) (hH : H.T = 0) : L = 0 := by
  rw [theoremF H (Field.zero_ne_one.symm) six_ne four_ne hB, hH, Semiring.mul_zero]

/-- **(42) at `χ = 1`**: `X_1(2h+1) = ε_h g(h) ḡ(h)/(6 · 36^h)` at `h ≢ 2 (mod 3)`, with `ε = ε_h`, `p = 2h`.
`H` is Theorem F's row at `√-3` for `Φ₂ + Φ₄ = 2Θ_𝒪(4w)` (`step2_42_sum`), whose `θ`-side is
`S + T = |θ_{(p)}[1/2; 0]|² + |θ_{(p)}[0; 1/2]|²`, and `hB` is its count, `κ_+ = 4`. `hH` is Lemma H at both,
with `d₂ = ∂^h θ₂(√-3)` and `d₄ = ∂^h θ₄(√-3)`. `step3` is the real part of RVZ (23) at `a = 2` (Step 3 of
`rvz-twists.md`), with `cφ = cos φ_h = ε√3/2`. `g(h) = (16√3)^h T_{θ₂}(√-3)` and `ḡ(h) = (16√3)^h T_{θ₄}(√-3)`. -/
theorem law42_one (P : P3Hyp R) {h : Nat} {s2 Sθ L d2 d4 cφ ε θ2 θ4 g gb Tg Tgb : R} (hs2 : s2 * s2 = 2)
    (H : FHyp R (2 * h) 1 12 6 Sθ) (hB : Sθ = 4 * L)
    (hpi : H.pi = P.pi) (hsD : H.sD = P.s3) (hs2y : H.s2y = s2 * P.q3) (hsD' : H.sD' = 2 * P.s3)
    (hH : H.T = 64 ^ h * (d2 * d2 + d4 * d4))
    (step3 : 2 * cφ * (d2 * d4) = (d2 * d2 + d4 * d4) / s2) (hcφ : 2 * cφ = ε * P.s3) (hε : ε * ε = 1)
    (hθ2 : 0 < θ2) (hθ4 : 0 < θ4)
    (jac : θ2 ^ 4 * θ4 ^ 4 = P.θ ^ 8 * ((2 - P.s3) / 4 * (1 - (2 - P.s3) / 4)))
    (hg : g = (16 * P.s3) ^ h * Tg) (hgb : gb = (16 * P.s3) ^ h * Tgb)
    (hd2 : d2 = Tg * θ2 * P.θ ^ (4 * h)) (hd4 : d4 = Tgb * θ4 * P.θ ^ (4 * h)) :
    g * gb / (6 * 36 ^ h) = ε * (H.fact * (H.pi / P.s3) ^ (2 * h) / P.Ω ^ (4 * h + 1) * L) := by
  have hF := theoremF H (Field.zero_ne_one.symm) six_ne four_ne hB
  have ht : 2 * (θ2 * θ4) = P.θ ^ 2 := by
    rw [(lam_sqrt3 P.s3_sq).1] at jac
    have e : θ2 * θ4 = P.θ ^ 2 / 2 := by
      apply pos_pow_inj (OrderedRing.mul_pos hθ2 hθ4)
        (by have := pow_pos' P.θ_pos 2; have := OrderedRing.mul_pos this (by grind : (0 : R) < 1 / 2); grind) 3
      rw [CommSemiring.mul_pow]; grind
    rw [e]; grind
  have hsum : d2 * d2 + d4 * d4 = ε * s2 * P.s3 * (d2 * d4) := by
    have h2 : s2 ≠ 0 := by intro h0; rw [h0] at hs2; grind
    have : d2 * d2 + d4 * d4 = s2 * (2 * cφ * (d2 * d4)) := by rw [step3]; grind
    rw [this, hcφ]; grind
  rw [hF, hsD, hs2y, hsD', hH, hsum, hd2, hd4, hg, hgb, hpi]
  have e : Tg * θ2 * P.θ ^ (4 * h) * (Tgb * θ4 * P.θ ^ (4 * h)) = Tg * Tgb * (θ2 * θ4) * P.θ ^ (8 * h) := by
    have : P.θ ^ (8 * h) = P.θ ^ (4 * h) * P.θ ^ (4 * h) := by
      rw [← Semiring.pow_add, show 4 * h + 4 * h = 8 * h by omega]
    rw [this]; grind
  rw [e]
  exact id42one hs2 P.s3_sq P.q3_sq (ne_of_pos' P.pi_pos) (ne_of_pos' P.s3_pos) (ne_of_pos' P.q3_pos) P.Ω_ne H.hfact
    P.omega ht hε h

/-- **(42) at `χ = 1`, `h ≡ 2 (mod 3)`**: the count gives `κ_+ = 0`, so `S + T = 0`, `d₂ = d₄ = 0` and `g(h) = 0`;
and the zeros row (`law42_zero`, with `H'` at `z₃`) gives `L = 0`. -/
theorem law42_one_zero (P : P3Hyp R) {h : Nat} {s2 Sθ Sθ' L d2 d4 θ2 g Tg : R} (hs2 : s2 * s2 = 2)
    (H : FHyp R (2 * h) 1 12 6 Sθ) (hB : Sθ = 0 * L) (hs2y : H.s2y = s2 * P.q3)
    (hH : H.T = 64 ^ h * (d2 * d2 + d4 * d4)) (hθ2 : 0 < θ2)
    (hg : g = (16 * P.s3) ^ h * Tg) (hd2 : d2 = Tg * θ2 * P.θ ^ (4 * h))
    (H' : FHyp R (2 * h) 1 3 6 Sθ') (hB' : Sθ' = 4 * L) (hH' : H'.T = 0) :
    g = 0 ∧ L = 0 := by
  have hL := law42_zero H' hB' hH'
  refine ⟨?_, hL⟩
  have hΦ : H.Φp = 0 := by
    have k : ∀ x : R, x * Sθ = 0 := fun x => by rw [hB]; grind
    have s3 := H.step3.trans (k _)
    have hc : (-(2 * H.pi) / H.sD') ^ (2 * h) ≠ 0 := by
      apply pow_ne
      have := H.hpi; have := H.hsD'
      intro h0
      have k : -(2 * H.pi) = -(2 * H.pi) / H.sD' * H.sD' := by
        rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm H.sD'⁻¹, Field.mul_inv_cancel H.hsD',
          Semiring.mul_one]
      rw [h0, Semiring.zero_mul] at k
      have := two_ne (V := R)
      grind
    by_cases hz : H.Φp = 0
    · exact hz
    · exact absurd s3 (mul_ne hc hz)
  have hT : H.T = 0 := by
    have st := H.star
    rw [hΦ, Semiring.mul_zero, hs2y] at st
    have h1 : ((-1 : R) ^ (2 * h)) ≠ 0 := pow_ne (by grind) _
    have h2 : s2 * P.q3 ≠ 0 := by
      have := P.q3_pos
      intro h0
      have hs : s2 = 0 := by
        have hq : P.q3 ≠ 0 := ne_of_pos' P.q3_pos
        have := congrArg (· * P.q3⁻¹) h0
        simp only [Semiring.zero_mul, Semiring.mul_assoc, Field.mul_inv_cancel hq, Semiring.mul_one] at this
        exact this
      rw [hs] at hs2; grind
    have := mul_ne h1 h2
    grind
  rw [hT] at hH
  have hd : d2 = 0 := by
    have h64 : (64 : R) ^ h ≠ 0 := pow_ne (by grind) h
    have hs : d2 * d2 + d4 * d4 = 0 := by
      by_cases hz : d2 * d2 + d4 * d4 = 0
      · exact hz
      · exact absurd hH.symm (mul_ne h64 hz)
    have a := OrderedRing.sq_nonneg (a := d2)
    have b := OrderedRing.sq_nonneg (a := d4)
    by_cases hz : d2 = 0
    · exact hz
    · have := OrderedRing.sq_pos hz; grind
  rw [hd] at hd2
  have hk : θ2 * P.θ ^ (4 * h) ≠ 0 := mul_ne (ne_of_pos' hθ2) (pow_ne (ne_of_pos' P.θ_pos) _)
  have hTg : Tg = 0 := by
    by_cases hz : Tg = 0
    · exact hz
    · exfalso; exact mul_ne hz hk (by rw [← Semiring.mul_assoc]; exact hd2.symm)
  rw [hg, hTg, Semiring.mul_zero]

end Laws

end ThetaLaws.Ternary.Rvz
