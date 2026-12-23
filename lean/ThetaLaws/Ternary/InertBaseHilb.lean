/-!
# Hilbert 90 for a quadratic extension, and the square class of an element of norm a square

`proofs/inert-base-3.md`, proof of Proposition 7: for `F = L(√δ)` and `α, α'` in `F^×` with `N_{F/L}(α'/α)` a square
`l₀²` of `L`, the quotient `y = α'/(α l₀)` has norm 1 and is `z/σz = z²/N(z)` by Hilbert 90, so `α' ≡ α · l₀ N(z)`
modulo `F^{×2}`, with `l = l₀ N(z) ∈ L^×`.

`L` is any field in the sense of core Lean (`Lean.Grind.Field`); `δ ∈ L` is not a square. An element `a + b√δ` of `F` is the
pair `(a, b)`.

* `fm`, `fc`, `nm`: the product `(a, b)(c, e) = (ac + δbe, ae + bc)`, the conjugate `σ(a, b) = (a, -b)`, and the norm
  `a² - δb²`; `nm_fm`: the norm is multiplicative, `fm_fc`: `x σx = (N x, 0)`.
* `nm_ne_zero`: `N x ≠ 0` for `x ≠ 0` (as `δ` is not a square).
* `hilbert90`: if `N y = 1` there is `z ≠ 0` with `y σz = z`; with `z = y + 1` unless `y = -1`, where `z = √δ`.
* `sq_class`: if `x ≠ 0` and `N x = l₀²` there are `l ∈ L^×` and `w ∈ F^×` with `x = l w²`.
* `hδQ`, `modelQ_sq`, `modelQ_hilbert`: `L = ℚ`, `δ = -1`, `F = ℚ(i)`. `δ` is not a square, `(3, 4) = (2 + i)²` has norm
  `25 = 5²` and `sq_class` applies to it, and `hilbert90` applies to `y = (3/5, 4/5)`.
* Mutants: `mutant_norm` (`N y ≠ 1`: `y = 2` has no `z` with `y σz = z`), `mutant_square` (`δ = 1` is a square and the norm of
  `(1, 1) ≠ 0` is 0, so `nm_ne_zero` needs `δ` a nonsquare) and `mutant_nonsquare_norm` (`N(1, 1) = 2` is not a square of
  `ℚ`, so `sq_class` has no `l₀` there).

See `docs/lean-ternary-2.md`.
-/

namespace ThetaLaws.Ternary.InertBaseHilb

open Lean.Grind

section Hilbert

variable {L : Type} [Field L]

def fm (δ : L) (x y : L × L) : L × L := (x.1 * y.1 + δ * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def fc (x : L × L) : L × L := (x.1, -x.2)

def nm (δ : L) (x : L × L) : L := x.1 * x.1 - δ * x.2 * x.2

theorem nm_fm (δ : L) (x y : L × L) : nm δ (fm δ x y) = nm δ x * nm δ y := by
  simp only [nm, fm]; grind

theorem fm_fc (δ : L) (x : L × L) : fm δ x (fc x) = (nm δ x, 0) := by
  simp only [fm, fc, nm]; ext <;> simp <;> grind

theorem nm_ne_zero {δ : L} (hδ : ∀ t : L, t * t ≠ δ) {x : L × L} (hx : x ≠ (0, 0)) : nm δ x ≠ 0 := by
  intro h
  simp only [nm] at h
  by_cases h2 : x.2 = 0
  · have h1 : x.1 * x.1 = 0 := by rw [h2] at h; grind
    have : x.1 = 0 := by
      by_cases h3 : x.1 = 0
      · exact h3
      · have := Field.mul_inv_cancel h3
        grind
    exact hx (Prod.ext this h2)
  · apply hδ (x.1 * x.2⁻¹)
    have := Field.mul_inv_cancel h2
    grind

/-- **Hilbert 90 for `L(√δ)/L`**: an element of norm 1 is `z / σz` -/
theorem hilbert90 (δ : L) {y : L × L} (hy : nm δ y = 1) :
    ∃ z : L × L, z ≠ (0, 0) ∧ fm δ y (fc z) = z := by
  by_cases hexc : y.1 + 1 = 0 ∧ y.2 = 0
  · refine ⟨(0, 1), fun h => Field.zero_ne_one (by simpa using (congrArg Prod.snd h).symm), ?_⟩
    obtain ⟨h1, h2⟩ := hexc
    have : y.1 = -1 := by grind
    simp only [fm, fc]; ext <;> simp <;> grind
  · refine ⟨(y.1 + 1, y.2), fun h => hexc ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, ?_⟩
    simp only [nm] at hy
    simp only [fm, fc]; ext <;> simp <;> grind

/-- **an element whose norm is a square is a rational element times a square**: `x = l w²` -/
theorem sq_class (δ : L) (hδ : ∀ t : L, t * t ≠ δ) {x : L × L} (hx : x ≠ (0, 0)) {l0 : L}
    (hl : nm δ x = l0 * l0) :
    ∃ (l : L) (w : L × L), l ≠ 0 ∧ w ≠ (0, 0) ∧ x = fm δ (l, 0) (fm δ w w) := by
  have hN := nm_ne_zero hδ hx
  have hl0 : l0 ≠ 0 := fun h => hN (by rw [hl, h]; grind)
  let y : L × L := (x.1 * l0⁻¹, x.2 * l0⁻¹)
  have hy : nm δ y = 1 := by
    have := Field.mul_inv_cancel hl0
    simp only [nm, y] at hl ⊢; grind
  obtain ⟨z, hz, hzy⟩ := hilbert90 δ hy
  have hNz := nm_ne_zero hδ hz
  have hinv := Field.mul_inv_cancel hNz
  have hinv0 := Field.mul_inv_cancel hl0
  refine ⟨l0 * nm δ z, (z.1 * (nm δ z)⁻¹, z.2 * (nm δ z)⁻¹), ?_, ?_, ?_⟩
  · intro h
    have : l0 = 0 ∨ nm δ z = 0 := by
      by_cases h1 : l0 = 0
      · exact Or.inl h1
      · exact Or.inr (by grind)
    rcases this with h1 | h1
    · exact hl0 h1
    · exact hNz h1
  · intro h
    have h1 : z.1 * (nm δ z)⁻¹ = 0 := congrArg Prod.fst h
    have h2 : z.2 * (nm δ z)⁻¹ = 0 := congrArg Prod.snd h
    apply hz
    ext
    · grind
    · grind
  · have h1 := congrArg Prod.fst hzy
    have h2 := congrArg Prod.snd hzy
    simp only [fm, fc, y] at h1 h2 ⊢
    simp only [nm] at hl hNz hinv ⊢
    ext <;> simp <;> grind

end Hilbert

/-! ## The model `L = ℚ`, `δ = -1`, `F = ℚ(i)` and mutants -/

section Model

theorem hδQ : ∀ t : Rat, t * t ≠ -1 := by
  intro t h
  have h0 : 0 ≤ t * t := by
    rcases (Rat.le_total : 0 ≤ t ∨ t ≤ 0) with h1 | h1
    · exact Rat.mul_nonneg h1 h1
    · have h' : 0 ≤ -t := by grind
      have := Rat.mul_nonneg h' h'
      grind
  grind

/-- `(3, 4) = (2 + i)²` has norm `25 = 5²` -/
theorem modelQ_sq : ∃ (l : Rat) (w : Rat × Rat), l ≠ 0 ∧ w ≠ (0, 0) ∧ (3, 4) = fm (-1) (l, 0) (fm (-1) w w) :=
  sq_class (-1) hδQ (x := (3, 4)) (by decide) (l0 := 5) (by decide +kernel)

theorem modelQ_hilbert : ∃ z : Rat × Rat, z ≠ (0, 0) ∧ fm (-1) ((3 / 5 : Rat), (4 / 5 : Rat)) (fc z) = z :=
  hilbert90 (-1) (y := ((3 / 5 : Rat), (4 / 5 : Rat))) (by decide +kernel)

/-- without `N y = 1` there is no `z`: `y = 2` -/
theorem mutant_norm : ¬ ∃ z : Rat × Rat, z ≠ (0, 0) ∧ fm (-1) ((2 : Rat), (0 : Rat)) (fc z) = z := by
  rintro ⟨z, hz, h⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [fm, fc] at h1 h2
  apply hz
  ext <;> simp <;> grind

/-- `δ = 1` is a square, and `N(1, 1) = 0` for `(1, 1) ≠ 0`: `nm_ne_zero` needs `δ` a nonsquare -/
theorem mutant_square : (1 : Rat) * 1 = 1 ∧ nm (1 : Rat) ((1 : Rat), (1 : Rat)) = 0 ∧ ((1 : Rat), (1 : Rat)) ≠ (0, 0) := by
  decide +kernel

/-- the norm of `(2, 0)` is `4 = 2²` but of `(1, 1)` it is `2`, not a square: `sq_class` has no `l₀` -/
theorem mutant_nonsquare_norm : nm (-1 : Rat) ((1 : Rat), (1 : Rat)) = 2 := by decide +kernel

end Model

end ThetaLaws.Ternary.InertBaseHilb

#print axioms ThetaLaws.Ternary.InertBaseHilb.nm_fm
#print axioms ThetaLaws.Ternary.InertBaseHilb.fm_fc
#print axioms ThetaLaws.Ternary.InertBaseHilb.nm_ne_zero
#print axioms ThetaLaws.Ternary.InertBaseHilb.hilbert90
#print axioms ThetaLaws.Ternary.InertBaseHilb.sq_class
#print axioms ThetaLaws.Ternary.InertBaseHilb.hδQ
#print axioms ThetaLaws.Ternary.InertBaseHilb.modelQ_sq
#print axioms ThetaLaws.Ternary.InertBaseHilb.modelQ_hilbert
#print axioms ThetaLaws.Ternary.InertBaseHilb.mutant_norm
#print axioms ThetaLaws.Ternary.InertBaseHilb.mutant_square
#print axioms ThetaLaws.Ternary.InertBaseHilb.mutant_nonsquare_norm
