import ThetaLaws.Ternary.RvzValue

/-!
# Lemma B of `rvz-twists.md` over `ℚ(√-3)`: the four rows of (42), and the sum at `χ = 1`

`L = S(6 W_L)/6` and `S_θ = S(3 W_θ)/3`. The checks run at each `p mod 3`: `z = ε_K(2) f_0(2) = -1/2`, and
`ū^{2p+1}` has period 3 in `p`.
-/

namespace ThetaLaws.Ternary.Rvz

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {V : Type} [Field V]

def T42a : List (Int × Int × Int) := [(-2, 4, 2), (2, 2, 4)]
def T42b : List (Int × Int × Int) := [(4, 8, 2), (-2, 2, 2), (4, 2, 8)]
def T42c : List (Int × Int × Int) := [(-4, 8, 2), (4, 2, 8)]
def T42d : List (Int × Int × Int) := [(6, 4, 2), (6, 2, 4)]
/-- `Φ₂ + Φ₄ = 2Θ_𝒪(4w)` at `√-3` (`step2_42_sum`): `Λ_4 = ℤ[√-3]` -/
def T42sum : List (Int × Int × Int) := [(6, 2, 2)]

theorem three_six [IsCharP V 0] : (3 : V) ≠ 0 ∧ (6 : V) ≠ 0 := by
  constructor
  · have := intCast_ne (V := V) (n := 3) (by decide); grind
  · have := intCast_ne (V := V) (n := 6) (by decide); grind

/-- **Lemma B, (42) `X_{-4}`** (`χ = (-4/·)`): `S_θ = (4/3) L` at every `p`. -/
theorem lemmaB_42a [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p) :
    S (fun a => Int.cast (thetaW F3 T42a a)) / 3 =
      4 / 3 * (S (fun a => iota ω (LWu F3 cube3 (2, 0) chim4 p a)) / 6) := by
  have h := three_six (V := V)
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42a) (by decide) chi8_chim4 (by decide +kernel); grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42a) (by decide) chi8_chim4 (by decide +kernel); grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42a) (by decide) chi8_chim4 (by decide +kernel); grind

/-- **Lemma B, (42) `X_{-8}`** (`χ = (-8/·)`): `S_θ = (4/3) L` at every `p`. -/
theorem lemmaB_42b [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p) :
    S (fun a => Int.cast (thetaW F3 T42b a)) / 3 =
      4 / 3 * (S (fun a => iota ω (LWu F3 cube3 (2, 0) chim8 p a)) / 6) := by
  have h := three_six (V := V)
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42b) (by decide) chi8_chim8 (by decide +kernel); grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42b) (by decide) chi8_chim8 (by decide +kernel); grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42b) (by decide) chi8_chim8 (by decide +kernel); grind

/-- **Lemma B, (42) `X_8`** (`χ = (8/·)`): `S_θ = (4/3) L` at every `p`. -/
theorem lemmaB_42c [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p) :
    S (fun a => Int.cast (thetaW F3 T42c a)) / 3 =
      4 / 3 * (S (fun a => iota ω (LWu F3 cube3 (2, 0) chi8 p a)) / 6) := by
  have h := three_six (V := V)
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42c) (by decide) chi8_chi8 (by decide +kernel); grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42c) (by decide) chi8_chi8 (by decide +kernel); grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 4) (L := T42c) (by decide) chi8_chi8 (by decide +kernel); grind

/-- **Lemma B, (42) zeros** (`χ = 1`, `(μ, ν) = (1/2, 1/2)` at `z_3`): `S_θ = κ L` with `κ = 4` at
`p ≡ 1 (mod 3)` and `κ = 0` otherwise. -/
theorem lemmaB_42d [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p) :
    S (fun a => Int.cast (thetaW F3 T42d a)) / 3 =
      (if p % 3 = 1 then 4 else 0) * (S (fun a => iota ω (LWu F3 cube3 (2, 0) chi1 p a)) / 6) := by
  have h := three_six (V := V)
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 0) (L := T42d) (by decide) chi8_chi1 (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 12) (L := T42d) (by decide) chi8_chi1 (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 0) (L := T42d) (by decide) chi8_chi1 (by decide +kernel)
    simp only [h]; grind

/-- **Lemma B, (42) at `χ = 1`, the sum** (`Φ₂ + Φ₄` at `√-3`): `S_θ = κ_+ L` with `κ_+ = 0` at `p ≡ 1 (mod 3)` and
`κ_+ = 4` otherwise. -/
theorem lemmaB_42sum [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke3 ω S p) :
    S (fun a => Int.cast (thetaW F3 T42sum a)) / 3 =
      (if p % 3 = 1 then 0 else 4) * (S (fun a => iota ω (LWu F3 cube3 (2, 0) chi1 p a)) / 6) := by
  have h := three_six (V := V)
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 12) (L := T42sum) (by decide) chi8_chi1 (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 0) (L := T42sum) (by decide) chi8_chi1 (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB3 hω hS h (c1 := 6) (c2 := 12) (L := T42sum) (by decide) chi8_chi1 (by decide +kernel)
    simp only [h]; grind

end ThetaLaws.Ternary.Rvz
