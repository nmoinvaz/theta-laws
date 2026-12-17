import ThetaLaws.Ternary.RvzQi
import ThetaLaws.Ternary.RvzQ3

/-!
# Theorem F of `rvz-twists.md`: the assembly of Step 5

Over a field `V` of characteristic 0 standing for `ℂ`. Steps 1 and 3, RVZ's factorization formula (23) with their
(9), and Hecke's Eisenstein series with RVZ (16), are the hypotheses `star` and `step3` of `FHyp`; `step3` carries
the lemma of Step 2 (`step2_*`). Lemma B (`lemmaB_*`) supplies `S_θ = κ L`. Then `theoremF` is Theorem F, with
`L = S(𝒪_K, W_L)` read as `L(ψ^{2k-1} ⊗ χ, k)` by the identity of the setting.
-/

namespace ThetaLaws.Ternary.Rvz

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {V : Type} [Field V]

/-- **Steps 1 and 3 of Theorem F** at a row with `z = (B + √-D')/(2A)`, `w` units and `K = ℚ(√-D)`, for
`S_θ` given. `T = |θ_{(p)}[μ; ν](z)|²`, `Φp = ∂^p Φ(w₀)` at `w₀ = i/(2√D')`, `fact = p!`, `s2y = √(2y)`,
`sD = √D` and `sD' = √D'`.

* `star`: `(⋆)`, from RVZ (23) at `a = 1`, `α = 0`, and RVZ (9) at weight 1.
* `step3`: `∂^p Φ(w₀) = (w√D/2π) (p!/2) (-4π v₀)^{-p} S_θ` with `v₀ = 1/(2√D')`, from Step 2, Hecke's
  Eisenstein series (RVZ (21), Diamond–Shurman §4.8) and RVZ (16). -/
structure FHyp (V : Type) [Field V] (p : Nat) (A D' w : V) (Sθ : V) where
  pi : V
  s2y : V
  sD : V
  sD' : V
  T : V
  Φp : V
  fact : V
  hpi : pi ≠ 0
  hsD : sD ≠ 0
  hsD' : sD' ≠ 0
  hD' : sD' * sD' = D'
  hfact : fact ≠ 0
  star : (4 * A / D') ^ p * Φp = (-1) ^ p * s2y * T
  step3 : (-(2 * pi) / sD') ^ p * Φp = w * sD / (2 * pi) * (fact / 2) * Sθ

/-- **Theorem F** (Step 5): `L = 4π√(2y)/(w√D p! κ) · (π√D'/(2A))^p · |θ_{(p)}|²`. -/
theorem four_ne [IsCharP V 0] : (4 : V) ≠ 0 := by have := intCast_ne (V := V) (n := 4) (by decide); grind

theorem theoremF [IsCharP V 0] {p : Nat} {A D' w Sθ κ L : V} (H : FHyp V p A D' w Sθ) (hA : A ≠ 0) (hw : w ≠ 0) (hκ : κ ≠ 0)
    (hB : Sθ = κ * L) :
    L = 4 * H.pi * H.s2y / (w * H.sD * H.fact * κ) * (H.pi * H.sD' / (2 * A)) ^ p * H.T := by
  cases H with
  | mk pi s2y sD sD' T Φp fact hpi hsD hsD' hD hf star step3 =>
  dsimp only
  subst hD hB
  have h2 := two_ne (V := V)
  have hr : 4 * A / (sD' * sD') * (pi * sD' / (2 * A)) = -1 * (-(2 * pi) / sD') := by grind
  have hpow : (4 * A / (sD' * sD')) ^ p * (pi * sD' / (2 * A)) ^ p = (-1) ^ p * (-(2 * pi) / sD') ^ p := by
    rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow, hr]
  have h4 : (4 * A / (sD' * sD')) ^ p ≠ 0 := by
    apply pow_ne
    have := four_ne (V := V)
    intro h; grind
  have hX : (-(2 * pi) / sD') ^ p * Φp = (pi * sD' / (2 * A)) ^ p * s2y * T := by
    have e : (4 * A / (sD' * sD')) ^ p * ((-(2 * pi) / sD') ^ p * Φp) =
        (4 * A / (sD' * sD')) ^ p * ((pi * sD' / (2 * A)) ^ p * s2y * T) := by
      calc (4 * A / (sD' * sD')) ^ p * ((-(2 * pi) / sD') ^ p * Φp)
          = (-(2 * pi) / sD') ^ p * ((4 * A / (sD' * sD')) ^ p * Φp) := by grind
        _ = (-(2 * pi) / sD') ^ p * ((-1) ^ p * s2y * T) := by rw [star]
        _ = (-1) ^ p * (-(2 * pi) / sD') ^ p * s2y * T := by grind
        _ = (4 * A / (sD' * sD')) ^ p * (pi * sD' / (2 * A)) ^ p * s2y * T := by rw [hpow]
        _ = _ := by grind
    generalize (4 * A / (sD' * sD')) ^ p = a at e h4
    generalize (-(2 * pi) / sD') ^ p * Φp = x at e ⊢
    generalize (pi * sD' / (2 * A)) ^ p * s2y * T = y at e ⊢
    grind
  rw [hX] at step3
  have hfw : w * sD * fact * κ ≠ 0 := by
    intro h; grind
  have h2A : 2 * A ≠ 0 := by intro h; grind
  have h2p : 2 * pi ≠ 0 := by intro h; grind
  have hss : sD' * sD' ≠ 0 := by intro h; grind
  generalize (pi * sD' / (2 * A)) ^ p = r at step3 ⊢
  grind

/-! ## The rows, with `κ` from Lemma B -/

theorem six_ne [IsCharP V 0] : (6 : V) ≠ 0 := by have := intCast_ne (V := V) (n := 6) (by decide); grind
theorem four_thirds_ne [IsCharP V 0] : (4 / 3 : V) ≠ 0 := by
  have := intCast_ne (V := V) (n := 4) (by decide); have := intCast_ne (V := V) (n := 3) (by decide); grind

/-- **Theorem F, RVZ** (`z₇`, `A = 1`, `D' = 7`, `w = 2`): `κ = 2` -/
theorem thmF_RVZ [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p)
    (H : FHyp V p 1 7 2 (S fun a => Int.cast (thetaW F7 T_RVZ a))) :
    S (fun _ => iota ω (1, 0)) / 2 =
      4 * H.pi * H.s2y / (2 * H.sD * H.fact * 2) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T :=
  theoremF H (Field.zero_ne_one.symm) two_ne two_ne (lemmaB_RVZ hω hS)

/-- **Theorem F, (41)** (`√-7`, `A = 1`, `D' = 28`): `κ = 4` -/
theorem thmF_41 [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p)
    (H : FHyp V p 1 28 2 (S fun a => Int.cast (thetaW F7 T41 a))) :
    S (fun a => iota ω (LW7 chi8 a)) / 2 =
      4 * H.pi * H.s2y / (2 * H.sD * H.fact * 4) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T :=
  theoremF H (Field.zero_ne_one.symm) two_ne four_ne (lemmaB_41 hω hS)

/-- **Theorem F, (44) first line** (`z'`, `A = 2`, `D' = 7`): `κ = 4` -/
theorem thmF_44a [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p)
    (H : FHyp V p 2 7 2 (S fun a => Int.cast (thetaW F7 T44a a))) :
    S (fun a => iota ω (LW7 chim4 a)) / 2 =
      4 * H.pi * H.s2y / (2 * H.sD * H.fact * 4) * (H.pi * H.sD' / (2 * 2)) ^ p * H.T :=
  theoremF H two_ne two_ne four_ne (lemmaB_44a hω hS)

/-- **Theorem F, (44) second line** (`√-7`, `A = 1`, `D' = 28`): `κ = 4` -/
theorem thmF_44b [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p)
    (H : FHyp V p 1 28 2 (S fun a => Int.cast (thetaW F7 T44b a))) :
    S (fun a => iota ω (LW7 chim8 a)) / 2 =
      4 * H.pi * H.s2y / (2 * H.sD * H.fact * 4) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T :=
  theoremF H (Field.zero_ne_one.symm) two_ne four_ne (lemmaB_44b hω hS)

/-- **Theorem F, (43) `θ₃`** (`i`, `A = 1`, `D' = 4`, `w = 4`): `κ = 4` at `p ≡ 0, 3 (mod 4)` -/
theorem thmF_43a [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke4 ω S p)
    (hp : p % 4 = 0 ∨ p % 4 = 3) (H : FHyp V p 1 4 4 (S fun a => Int.cast (thetaW4 T43a a))) :
    S (fun a => iota ω (LWu F4 U4 (-2, 2) chi1 p a)) / 4 =
      4 * H.pi * H.s2y / (4 * H.sD * H.fact * 4) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T := by
  have hB := lemmaB_43a hω hS
  simp only [hp, ↓reduceIte] at hB
  exact theoremF H (Field.zero_ne_one.symm) four_ne four_ne hB

/-- **Theorem F, (43) `η³`** (`i`, `A = 1`, `D' = 4`, `w = 4`): `κ = 4` at `p ≡ 1, 2 (mod 4)` -/
theorem thmF_43b [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke4 ω S p)
    (hp : p % 4 = 1 ∨ p % 4 = 2) (H : FHyp V p 1 4 4 (S fun a => Int.cast (thetaW4 T43b a))) :
    S (fun a => iota ω (LWu F4 U4 (-2, 2) chi1 p a)) / 4 =
      4 * H.pi * H.s2y / (4 * H.sD * H.fact * 4) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T := by
  have hB := lemmaB_43b hω hS
  simp only [hp, ↓reduceIte] at hB
  exact theoremF H (Field.zero_ne_one.symm) four_ne four_ne hB

/-- **Theorem F, (43) `θ₄`** (`i`, `A = 1`, `D' = 4`, `w = 4`): `κ = 2` -/
theorem thmF_43c [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke4 ω S p)
    (H : FHyp V p 1 4 4 (S fun a => Int.cast (thetaW4 T43c a))) :
    S (fun a => iota ω (LWu F4 U4 (-2, 2) chi8 p a)) / 4 =
      4 * H.pi * H.s2y / (4 * H.sD * H.fact * 2) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T :=
  theoremF H (Field.zero_ne_one.symm) four_ne two_ne (lemmaB_43c hω hS)

/-- **Theorem F, (42) `X_{-4}`** (`z₃`, `A = 1`, `D' = 3`, `w = 6`): `κ = 4/3` -/
theorem thmF_42a [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p)
    (H : FHyp V p 1 3 6 (S (fun a => Int.cast (thetaW F3 T42a a)) / 3)) :
    S (fun a => iota ω (LWu F3 cube3 (2, 0) chim4 p a)) / 6 =
      4 * H.pi * H.s2y / (6 * H.sD * H.fact * (4 / 3)) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T :=
  theoremF H (Field.zero_ne_one.symm) six_ne four_thirds_ne (lemmaB_42a hω hS)

/-- **Theorem F, (42) `X_{-8}`** (`√-3`, `A = 1`, `D' = 12`, `w = 6`): `κ = 4/3` -/
theorem thmF_42b [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p)
    (H : FHyp V p 1 12 6 (S (fun a => Int.cast (thetaW F3 T42b a)) / 3)) :
    S (fun a => iota ω (LWu F3 cube3 (2, 0) chim8 p a)) / 6 =
      4 * H.pi * H.s2y / (6 * H.sD * H.fact * (4 / 3)) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T :=
  theoremF H (Field.zero_ne_one.symm) six_ne four_thirds_ne (lemmaB_42b hω hS)

/-- **Theorem F, (42) `X_8`** (`√-3`, `A = 1`, `D' = 12`, `w = 6`): `κ = 4/3` -/
theorem thmF_42c [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p)
    (H : FHyp V p 1 12 6 (S (fun a => Int.cast (thetaW F3 T42c a)) / 3)) :
    S (fun a => iota ω (LWu F3 cube3 (2, 0) chi8 p a)) / 6 =
      4 * H.pi * H.s2y / (6 * H.sD * H.fact * (4 / 3)) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T :=
  theoremF H (Field.zero_ne_one.symm) six_ne four_thirds_ne (lemmaB_42c hω hS)

/-- **Theorem F, (42) zeros** (`z₃`, `A = 1`, `D' = 3`, `w = 6`): `κ = 4` at `p ≡ 1 (mod 3)` -/
theorem thmF_42d [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p)
    (hp : p % 3 = 1) (H : FHyp V p 1 3 6 (S (fun a => Int.cast (thetaW F3 T42d a)) / 3)) :
    S (fun a => iota ω (LWu F3 cube3 (2, 0) chi1 p a)) / 6 =
      4 * H.pi * H.s2y / (6 * H.sD * H.fact * 4) * (H.pi * H.sD' / (2 * 1)) ^ p * H.T := by
  have hB := lemmaB_42d hω hS
  simp only [hp, ↓reduceIte] at hB
  exact theoremF H (Field.zero_ne_one.symm) six_ne four_ne hB

end ThetaLaws.Ternary.Rvz
