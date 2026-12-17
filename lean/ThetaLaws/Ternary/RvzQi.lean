import ThetaLaws.Ternary.RvzValue

/-!
# Lemma B of `rvz-twists.md` over `ℚ(i)`: the three lines of (43)

`L = S(4 W_L)/4`. The checks run at each `p mod 4`: `z = f_0(1 + i) = (-i)^p (1 - i)/2` has period 4 in `p`,
and `ū^{2p+1}` period 2.
-/

namespace ThetaLaws.Ternary.Rvz

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {V : Type} [Field V]

def T43a : List (Int × Int × Int) := [(1, 2, 1), (-2, 2, 2), (2, 2, 4)]
def T43b : List (Int × Int × Int) := [(-1, 2, 1), (2, 2, 4)]
def T43c : List (Int × Int × Int) := [(1, 2, 2)]

/-- **Lemma B, (43) `θ_3`** (`χ = 1`): `S_θ = κ L` with `κ = 4` at `p ≡ 0, 3 (mod 4)` and `κ = 0` at
`p ≡ 1, 2`. -/
theorem lemmaB_43a [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke4 ω S p) :
    S (fun a => Int.cast (thetaW4 T43a a)) =
      (if p % 4 = 0 ∨ p % 4 = 3 then 4 else 0) * (S (fun a => iota ω (LWu F4 U4 (-2, 2) chi1 p a)) / 4) := by
  have h4 : (4 : V) ≠ 0 := by have := intCast_ne (V := V) (n := 4) (by decide); grind
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h | h | h | h
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 4) (L := T43a) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 0) (L := T43a) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 0) (L := T43a) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 4) (L := T43a) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind

/-- **Lemma B, (43) `η³`** (`χ = 1`): `S_θ = κ L` with `κ = 4` at `p ≡ 1, 2 (mod 4)` and `κ = 0` at
`p ≡ 0, 3`. -/
theorem lemmaB_43b [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke4 ω S p) :
    S (fun a => Int.cast (thetaW4 T43b a)) =
      (if p % 4 = 1 ∨ p % 4 = 2 then 4 else 0) * (S (fun a => iota ω (LWu F4 U4 (-2, 2) chi1 p a)) / 4) := by
  have h4 : (4 : V) ≠ 0 := by have := intCast_ne (V := V) (n := 4) (by decide); grind
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h | h | h | h
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 0) (L := T43b) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 4) (L := T43b) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 4) (L := T43b) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 0) (L := T43b) (by decide) chi8_chi1 (by decide) (by decide +kernel)
    simp only [h]; grind

/-- **Lemma B, (43) `θ_4`** (`χ = (8/·)`): `S_θ = 2L` at every `p`. -/
theorem lemmaB_43c [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke4 ω S p) :
    S (fun a => Int.cast (thetaW4 T43c a)) = 2 * (S (fun a => iota ω (LWu F4 U4 (-2, 2) chi8 p a)) / 4) := by
  have h4 : (4 : V) ≠ 0 := by have := intCast_ne (V := V) (n := 4) (by decide); grind
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h | h | h | h
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 2) (L := T43c) (by decide) chi8_chi8 (by decide) (by decide +kernel)
    grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 2) (L := T43c) (by decide) chi8_chi8 (by decide) (by decide +kernel)
    grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 2) (L := T43c) (by decide) chi8_chi8 (by decide) (by decide +kernel)
    grind
  · have := lemmaB4 hω hS h (c1 := 4) (c2 := 2) (L := T43c) (by decide) chi8_chi8 (by decide) (by decide +kernel)
    grind

end ThetaLaws.Ternary.Rvz
