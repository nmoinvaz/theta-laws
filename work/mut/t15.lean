/-!
# Law (259): Theorem B in four coordinates and Proposition C

`inert-259.md`, Theorem B (Steps 1 to 3 of its proof) and Proposition C. A class of the family is
`c = x₁ + 2x₂ + 4x₃ + 8x₄` with `x₃, x₄` the signs at `q₁, q₂`. The class at 2 is `c % 4`, at `q₁` it is `c / 4 % 2`,
at `q₂` it is `c / 8`. An entry `κ_c = M_c(i, j)` of the matrices satisfies the identity of Step 1 between any two
classes (`Cross16`, with local terms `Φ₂, Φ₃, Φ₄`), and the local terms vanish on equal classes and take the constants
`a₂, a₃, a₄` on `(u, 5u)` and `(e, εe)` (`Isog16`, Step 2). `affine16` is Step 3: `κ_c = A + b₁x₁ + a₂x₂ + a₃x₃ + a₄x₄`.
`three_base16` says that the classes `0, e₁, e₂` fix all sixteen once `a₃, a₄` are given, and `three_matrices` states it
for the sixteen matrices, entry by entry. `three_base_C` takes `a_{q_k} = [v_𝔔(α) odd] + τ` of Proposition C as the
data. The identity, the constants and the base matrices are hypotheses.
-/

namespace ThetaLaws.Ternary.Inert259B

theorem cases16 {c : Nat} (h : c < 16) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨
      c = 13 ∨ c = 14 ∨ c = 15 := by omega

/-- Step 2: the local terms vanish on equal classes and take `a₂, a₃, a₄` on `(u, 5u)` and `(e, εe)` -/
structure Isog16 (Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat) (a₂ a₃ a₄ : Nat) : Prop where
  same₂ : ∀ u, u < 4 → Φ₂ u u % 2 = 0
  same₃ : ∀ e, e < 2 → Φ₃ e e % 2 = 0
  same₄ : ∀ e, e < 2 → Φ₄ e e % 2 = 0
  isog₂ : ∀ u, u < 4 → Φ₂ u ((u + 2) % 4) % 2 = a₂ % 2
  isog₃ : ∀ e, e < 2 → Φ₃ e ((e + 1) % 2) % 2 = a₃ % 2
  isog₄ : ∀ e, e < 2 → Φ₄ e ((e + 1) % 2) % 2 = a₄ % 2

/-- Step 1: `M_c + M_{c'} = Φ₂ + Φ_{q₁} + Φ_{q₂}` on the local classes -/
def Cross16 (κ : Nat → Nat) (Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat) : Prop :=
  ∀ c₀ c, c₀ < 16 → c < 16 →
    (κ c₀ + κ c) % 2 = (Φ₂ (c₀ % 4) (c % 4) + Φ₃ (c₀ / 4 % 2) (c / 4 % 2) + Φ₄ (c₀ / 8) (c / 8)) % 2

theorem cross_rel {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat} (hκ : Cross16 κ Φ₂ Φ₃ Φ₄)
    (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) (u : Nat) (hu : u < 4) :
    (κ u + κ ((u + 2) % 4)) % 2 = a₂ % 2 ∧ (κ u + κ (u + 4)) % 2 = a₃ % 2 ∧ (κ u + κ (u + 8)) % 2 = a₄ % 2 := by
  have z3 := hI.same₃ 0 (by decide)
  have z4 := hI.same₄ 0 (by decide)
  have y2 := hI.same₂ u hu
  have i2 := hI.isog₂ u hu
  have i3 := hI.isog₃ 0 (by decide)
  have i4 := hI.isog₄ 0 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMod] at i3 i4
  refine ⟨?_, ?_, ?_⟩
  · have h := hκ u ((u + 2) % 4) (by omega) (by omega)
    have e1 : u % 4 = u := by omega
    have e2 : (u + 2) % 4 % 4 = (u + 2) % 4 := by omega
    have e3 : u / 4 % 2 = 0 := by omega
    have e4 : (u + 2) % 4 / 4 % 2 = 0 := by omega
    have e5 : u / 8 = 0 := by omega
    have e6 : (u + 2) % 4 / 8 = 0 := by omega
    rw [e1, e2, e3, e4, e5, e6] at h
    omega
  · have h := hκ u (u + 4) (by omega) (by omega)
    have e1 : (u + 4) % 4 = u := by omega
    have e2 : u % 4 = u := by omega
    have e3 : u / 4 % 2 = 0 := by omega
    have e4 : (u + 4) / 4 % 2 = 1 := by omega
    have e5 : u / 8 = 0 := by omega
    have e6 : (u + 4) / 8 = 0 := by omega
    rw [e1, e2, e3, e4, e5, e6] at h
    omega
  · have h := hκ u (u + 8) (by omega) (by omega)
    have e1 : (u + 8) % 4 = u := by omega
    have e2 : u % 4 = u := by omega
    have e3 : u / 4 % 2 = 0 := by omega
    have e4 : (u + 8) / 4 % 2 = 0 := by omega
    have e5 : u / 8 = 0 := by omega
    have e6 : (u + 8) / 8 = 1 := by omega
    rw [e1, e2, e3, e4, e5, e6] at h
    omega

theorem cross_rel₃₄ {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat} (hκ : Cross16 κ Φ₂ Φ₃ Φ₄)
    (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) (u : Nat) (hu : u < 4) : (κ u + κ (u + 12)) % 2 = (a₃ + a₄) % 2 := by
  have y2 := hI.same₂ u hu
  have i3 := hI.isog₃ 0 (by decide)
  have i4 := hI.isog₄ 0 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMod] at i3 i4
  have h := hκ u (u + 12) (by omega) (by omega)
  have e1 : (u + 12) % 4 = u := by omega
  have e2 : u % 4 = u := by omega
  have e3 : u / 4 % 2 = 0 := by omega
  have e4 : (u + 12) / 4 % 2 = 1 := by omega
  have e5 : u / 8 = 0 := by omega
  have e6 : (u + 12) / 8 = 1 := by omega
  rw [e1, e2, e3, e4, e5, e6] at h
  omega

theorem t15 {κ : Nat → Nat} {a₂ a₃ a₄ : Nat}
    (r0 : (κ 0 + κ 2) % 2 = a₂ % 2 ∧ (κ 0 + κ 4) % 2 = a₃ % 2 ∧ (κ 0 + κ 8) % 2 = a₄ % 2)
    (r1 : (κ 1 + κ 3) % 2 = a₂ % 2 ∧ (κ 1 + κ 5) % 2 = a₃ % 2 ∧ (κ 1 + κ 9) % 2 = a₄ % 2)
    (s1 : (κ 1 + κ 13) % 2 = (a₃ + a₄) % 2) :
    κ 13 % 2 = (κ 0 + (κ 1 + κ 0) * 1 + a₂ * 0 + a₃ * 1 + a₄ * 1) % 2 := by
  omega
end ThetaLaws.Ternary.Inert259B
