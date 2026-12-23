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

theorem affine4 (f : Nat → Nat) (a : Nat) (h0 : (f 0 + f 2) % 2 = a % 2) (h1 : (f 1 + f 3) % 2 = a % 2) :
    ∀ u, u < 4 → f u % 2 = (f 0 + (f 1 + f 0) * (u % 2) + a * (u / 2)) % 2 := by
  intro u hu
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

theorem lift16 {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat} (hκ : Cross16 κ Φ₂ Φ₃ Φ₄)
    (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) (u j : Nat) (hu : u < 4) (hj : j < 4) :
    κ (u + 4 * j) % 2 = (κ u + a₃ * (j % 2) + a₄ * (j / 2)) % 2 := by
  obtain ⟨-, b, c⟩ := cross_rel hκ hI u hu
  have d := cross_rel₃₄ hκ hI u hu
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceMul] <;> omega

theorem base16 {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat} (hκ : Cross16 κ Φ₂ Φ₃ Φ₄)
    (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) :
    ∀ u, u < 4 → κ u % 2 = (κ 0 + (κ 1 + κ 0) * (u % 2) + a₂ * (u / 2)) % 2 :=
  affine4 κ a₂ (cross_rel hκ hI 0 (by decide)).1 (cross_rel hκ hI 1 (by decide)).1

/-- Theorem B, Step 3: `κ_c = A + b₁x₁ + a₂x₂ + a₃x₃ + a₄x₄` with `A = κ₀`, `b₁ = κ₁ + κ₀`, `c = u + 4j` -/
theorem affine16' {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat} (hκ : Cross16 κ Φ₂ Φ₃ Φ₄)
    (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) (u j : Nat) (hu : u < 4) (hj : j < 4) :
    κ (u + 4 * j) % 2 =
      (κ 0 + (κ 1 + κ 0) * (u % 2) + a₂ * (u / 2) + a₃ * (j % 2) + a₄ * (j / 2)) % 2 := by
  have h1 := lift16 hκ hI u j hu hj
  have h2 := base16 hκ hI u hu
  omega

theorem affine16 {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat} (hκ : Cross16 κ Φ₂ Φ₃ Φ₄)
    (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) :
    ∀ c, c < 16 → κ c % 2 =
      (κ 0 + (κ 1 + κ 0) * (c % 2) + a₂ * (c / 2 % 2) + a₃ * (c / 4 % 2) + a₄ * (c / 8)) % 2 := by
  intro c hc
  have h := affine16' hκ hI (c % 4) (c / 4) (by omega) (by omega)
  have e : c % 4 + 4 * (c / 4) = c := by omega
  have e1 : c % 4 % 2 = c % 2 := by omega
  have e2 : c % 4 / 2 = c / 2 % 2 := by omega
  have e3 : c / 4 % 2 = c / 4 % 2 := rfl
  have e4 : c / 4 / 2 = c / 8 := by omega
  rw [e, e1, e2, e4] at h
  exact h

/-- the classes `0, e₁, e₂` fix all sixteen once `a₃, a₄` are given -/
theorem three_base16 {κ κ' : Nat → Nat} {Φ₂ Φ₃ Φ₄ Φ₂' Φ₃' Φ₄' : Nat → Nat → Nat} {a₂ a₂' a₃ a₄ : Nat}
    (hκ : Cross16 κ Φ₂ Φ₃ Φ₄) (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄)
    (hκ' : Cross16 κ' Φ₂' Φ₃' Φ₄') (hI' : Isog16 Φ₂' Φ₃' Φ₄' a₂' a₃ a₄)
    (h0 : κ 0 % 2 = κ' 0 % 2) (h1 : κ 1 % 2 = κ' 1 % 2) (h2 : κ 2 % 2 = κ' 2 % 2) :
    ∀ c, c < 16 → κ c % 2 = κ' c % 2 := by
  have A2 := base16 hκ hI 2 (by decide)
  have B2 := base16 hκ' hI' 2 (by decide)
  simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at A2 B2
  have ha : a₂ % 2 = a₂' % 2 := by omega
  have hb : ∀ x, a₂ * x % 2 = a₂' * x % 2 := fun x => by rw [Nat.mul_mod, ha, ← Nat.mul_mod]
  have hb1 : ∀ x, (κ 1 + κ 0) * x % 2 = (κ' 1 + κ' 0) * x % 2 := fun x => by
    rw [Nat.mul_mod, show (κ 1 + κ 0) % 2 = (κ' 1 + κ' 0) % 2 by omega, ← Nat.mul_mod]
  intro c hc
  have A := affine16 hκ hI c hc
  have B := affine16 hκ' hI' c hc
  have x1 := hb (c / 2 % 2)
  have x2 := hb1 (c % 2)
  omega

/-- the sixteen matrices, entry by entry: `M c e` is the entry `e` of `M_c`, and each entry has its own local terms
and constants -/
theorem three_matrices {M M' : Nat → Nat → Nat} {Φ₂ Φ₃ Φ₄ Φ₂' Φ₃' Φ₄' : Nat → Nat → Nat → Nat}
    {a₂ a₂' a₃ a₄ : Nat → Nat}
    (hκ : ∀ e, Cross16 (fun c => M c e) (Φ₂ e) (Φ₃ e) (Φ₄ e))
    (hI : ∀ e, Isog16 (Φ₂ e) (Φ₃ e) (Φ₄ e) (a₂ e) (a₃ e) (a₄ e))
    (hκ' : ∀ e, Cross16 (fun c => M' c e) (Φ₂' e) (Φ₃' e) (Φ₄' e))
    (hI' : ∀ e, Isog16 (Φ₂' e) (Φ₃' e) (Φ₄' e) (a₂' e) (a₃ e) (a₄ e))
    (h0 : ∀ e, M 0 e % 2 = M' 0 e % 2) (h1 : ∀ e, M 1 e % 2 = M' 1 e % 2) (h2 : ∀ e, M 2 e % 2 = M' 2 e % 2) :
    ∀ c, c < 16 → ∀ e, M c e % 2 = M' c e % 2 :=
  fun c hc e => three_base16 (hκ e) (hI e) (hκ' e) (hI' e) (h0 e) (h1 e) (h2 e) c hc

/-- Proposition C as the data of the constants: `a_{q_k} = [v_𝔔(α) odd] + τ`, with `τ = 1` exactly where neither
class is zero at `q_k` and `F_ξ` is inert at the prime of degree 1 -/
def aq (v τ : Nat) : Nat := (v + τ) % 2

theorem three_base_C {κ κ' : Nat → Nat} {Φ₂ Φ₃ Φ₄ Φ₂' Φ₃' Φ₄' : Nat → Nat → Nat} {a₂ a₂' : Nat} {v₃ τ₃ v₄ τ₄ : Nat}
    (hκ : Cross16 κ Φ₂ Φ₃ Φ₄) (hI : Isog16 Φ₂ Φ₃ Φ₄ a₂ (aq v₃ τ₃) (aq v₄ τ₄))
    (hκ' : Cross16 κ' Φ₂' Φ₃' Φ₄') (hI' : Isog16 Φ₂' Φ₃' Φ₄' a₂' (aq v₃ τ₃) (aq v₄ τ₄))
    (h0 : κ 0 % 2 = κ' 0 % 2) (h1 : κ 1 % 2 = κ' 1 % 2) (h2 : κ 2 % 2 = κ' 2 % 2) :
    ∀ c, c < 16 → κ c % 2 = κ' c % 2 :=
  three_base16 hκ hI hκ' hI' h0 h1 h2

end ThetaLaws.Ternary.Inert259B

#print axioms ThetaLaws.Ternary.Inert259B.affine16
#print axioms ThetaLaws.Ternary.Inert259B.three_base16
#print axioms ThetaLaws.Ternary.Inert259B.three_matrices
#print axioms ThetaLaws.Ternary.Inert259B.three_base_C
