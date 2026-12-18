import ThetaLaws.Congruent.Law2

/-!
# The quadratic residue symbol mod `π` in `ℤ[i]`, as cited laws

The theta-side proofs of `proofs/congruent-hexagonal.md` read Jacobi symbols `(d/n)` of rational `d` through the
quadratic symbol `(α/π_n)₂` of `ℤ[i]`: `d ≡ α (mod π_n)` for some product `α` of units, squares and known factors.
`GSym` collects the laws of that symbol the proofs use. `GI.Coprime` is a Bézout relation, under which the symbol is
`±1`.
-/

namespace ThetaLaws.Congruent

/-- `ab = 1` in `ℤ` gives `a = ±1` -/
theorem int_unit {a b : Int} (h : a * b = 1) : a = 1 ∨ a = -1 := by
  have h1 := Int.natAbs_mul a b
  rw [h] at h1
  have : a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1.symm
  omega

namespace GI

instance : Add GI := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub GI := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

@[simp] theorem add_re (x y : GI) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GI) : (x + y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : GI) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GI) : (x - y).im = x.im - y.im := rfl

/-- `N(x) = re² + im²` -/
def norm (x : GI) : Int := x.re * x.re + x.im * x.im

theorem norm_mul (x y : GI) : (x * y).norm = x.norm * y.norm := by simp only [norm, mul_re, mul_im]; grind

theorem norm_nonneg (x : GI) : 0 ≤ x.norm := by
  have h1 := sq_natAbs x.re; have h2 := sq_natAbs x.im
  simp only [norm]; rw [← h1, ← h2]; omega

/-- the units: `N(x) = 1` gives `x = ±1, ±i` -/
theorem norm_one {x : GI} (h : x.norm = 1) :
    x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ := by
  have h1 := sq_natAbs x.re; have h2 := sq_natAbs x.im
  simp only [norm] at h
  rw [← h1, ← h2] at h
  have hs : x.re.natAbs * x.re.natAbs + x.im.natAbs * x.im.natAbs = 1 := by omega
  have ha : x.re.natAbs ≤ 1 := by
    by_cases h3 : 2 ≤ x.re.natAbs
    · have := Nat.mul_le_mul h3 h3; omega
    · omega
  have hb : x.im.natAbs ≤ 1 := by
    by_cases h3 : 2 ≤ x.im.natAbs
    · have := Nat.mul_le_mul h3 h3; omega
    · omega
  obtain ⟨r, i⟩ := x
  simp only at ha hb hs ⊢
  rcases (by omega : r.natAbs = 0 ∨ r.natAbs = 1) with h4 | h4 <;>
    rcases (by omega : i.natAbs = 0 ∨ i.natAbs = 1) with h5 | h5 <;> rw [h4, h5] at hs <;> simp at hs
  · have : r = 0 := by omega
    rcases (by omega : i = 1 ∨ i = -1) with h6 | h6 <;> simp [this, h6]
  · have : i = 0 := by omega
    rcases (by omega : r = 1 ∨ r = -1) with h6 | h6 <;> simp [this, h6]

/-- `x` and `y` are coprime: `x u + y v = 1` -/
def Coprime (x y : GI) : Prop := ∃ u v : GI, x * u + y * v = ofInt 1

end GI

open GI in
/-- **The quadratic symbol `(α/π)₂` of `ℤ[i]`** at a primary `π` of norm `n ≡ 1 (mod 4)` with no rational prime
factor (Ireland and Rosen, Ch. 9, §8, extended multiplicatively over the primes of `π`): multiplicative in `α`,
periodic mod `π`, `(a/π)₂ = (a/n)` for rational `a` since `ℤ[i]/π ≅ ℤ/n`, and `(i/π)₂ = (-1)^{(n-1)/4}`. -/
structure GSym (S : Jacobi) (π : GI) where
  χ : GI → Int
  norm4 : π.norm % 4 = 1
  mul : ∀ α β, χ (α * β) = χ α * χ β
  period : ∀ α γ, χ (α + π * γ) = χ α
  rat : ∀ a : Int, χ (ofInt a) = S.J a π.norm.natAbs
  unit_i : χ I = if π.norm % 8 = 1 then 1 else -1

namespace GSym

open GI

variable {S : Jacobi} {π : GI} (G : GSym S π)

theorem odd (G : GSym S π) : π.norm.natAbs % 2 = 1 := by have := G.norm4; omega

theorem one : G.χ (ofInt 1) = 1 := by rw [G.rat]; exact S.one G.odd

/-- `α ≡ β (mod π)` gives equal symbols -/
theorem congr {α β γ : GI} (h : α = β + π * γ) : G.χ α = G.χ β := by rw [h, G.period]

/-- a unit mod `π` has symbol `±1`, and its square has symbol 1 -/
theorem sign_of_coprime {α : GI} (h : GI.Coprime α π) : G.χ α * G.χ α = 1 := by
  obtain ⟨u, v, huv⟩ := h
  have hre := congrArg GI.re huv
  have him := congrArg GI.im huv
  simp only [mul_re, mul_im, add_re, add_im, ofInt] at hre him
  have h1 : G.χ α * G.χ u = 1 := by
    rw [← G.mul, ← G.one]
    exact G.congr (γ := ofInt (-1) * v) (by
      apply ext' <;> simp only [mul_re, mul_im, add_re, add_im, ofInt] <;> grind)
  have : G.χ α = 1 ∨ G.χ α = -1 := by
    rcases int_unit h1 with h | h <;> simp [h]
  rcases this with h | h <;> rw [h] <;> decide

theorem sq {α : GI} (h : GI.Coprime α π) : G.χ (α * α) = 1 := by rw [G.mul]; exact G.sign_of_coprime h

end GSym

end ThetaLaws.Congruent
