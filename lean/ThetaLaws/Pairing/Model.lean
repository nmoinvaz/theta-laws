import ThetaLaws.Pairing.Lw

/-!
# `K_ν` and `L_w`, given by their integers and residues

Core Lean has no 2-adic numbers, so `𝒪 = ℤ₂[ν]` is an abstract commutative ring with `ν² = -2` (`Adic`), and the
facts used about it are the fields of `Local`, each a standard property of a complete discrete valuation ring or of
the Hilbert symbol. `red k` is the residue mod `ν^k`, as a canonical pair. The finite checks of `Local82.lean` run on
residues; `Bridge82.lean` carries them to `𝒪` through these fields.
-/

namespace ThetaLaws.Pairing

open Zn

/-- the ring of integers `𝒪` of `K_ν = ℚ₂(√-2)`, with `ν = √-2` -/
structure Adic where
  O : Type
  [ring : Lean.Grind.CommRing O]
  nu : O
  nu_sq : nu * nu = -2

attribute [instance] Adic.ring

instance (A : Adic) : IntCast A.O := Lean.Grind.Ring.intCast

namespace Adic

variable (A : Adic)

/-- `ℤ[ν] → 𝒪` -/
def emb (x : Zn) : A.O := (x.a : A.O) + (x.b : A.O) * A.nu

/-- `x ≡ y (mod ν^k)` -/
def cong (k : Nat) (x y : A.O) : Prop := ∃ e, x = y + A.nu ^ k * e

variable {A}

theorem emb_add (x y : Zn) : A.emb (x + y) = A.emb x + A.emb y := by
  simp only [emb, Zn.add_a, Zn.add_b]; grind

theorem emb_sub (x y : Zn) : A.emb (x - y) = A.emb x - A.emb y := by
  simp only [emb, Zn.sub_a, Zn.sub_b]; grind

theorem emb_neg (x : Zn) : A.emb (-x) = -A.emb x := by
  simp only [emb, Zn.neg_a, Zn.neg_b]; grind

theorem emb_mul (x y : Zn) : A.emb (x * y) = A.emb x * A.emb y := by
  have := A.nu_sq
  simp only [emb, Zn.mul_a, Zn.mul_b]; grind

theorem emb_nu : A.emb Zn.nu = A.nu := by simp only [emb, Zn.nu]; grind

theorem emb_ofInt (n : Int) : A.emb (ofInt n) = (n : A.O) := by simp only [emb, ofInt]; grind

theorem emb_one : A.emb 1 = 1 := by
  show A.emb ⟨1, 0⟩ = 1
  simp only [emb]; grind

theorem emb_zero : A.emb ⟨0, 0⟩ = 0 := by simp only [emb]; grind

theorem emb_pw (n : Nat) : A.emb (pw n) = A.nu ^ n := by
  induction n with
  | zero => simp only [pw]; rw [emb_one]; grind
  | succ n ih => simp only [pw]; rw [emb_mul, ih, emb_nu]; grind

theorem cong_refl (k : Nat) (x : A.O) : A.cong k x x := ⟨0, by grind⟩

theorem cong_add {k : Nat} {x y x' y' : A.O} (h : A.cong k x x') (h' : A.cong k y y') :
    A.cong k (x + y) (x' + y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨e + f, by grind⟩

theorem cong_sub {k : Nat} {x y x' y' : A.O} (h : A.cong k x x') (h' : A.cong k y y') :
    A.cong k (x - y) (x' - y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨e - f, by grind⟩

theorem cong_neg {k : Nat} {x x' : A.O} (h : A.cong k x x') : A.cong k (-x) (-x') := by
  obtain ⟨e, rfl⟩ := h; exact ⟨-e, by grind⟩

theorem cong_mul {k : Nat} {x y x' y' : A.O} (h : A.cong k x x') (h' : A.cong k y y') :
    A.cong k (x * y) (x' * y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨x' * f + e * y' + A.nu ^ k * e * f, by grind⟩

theorem cong_trans {k : Nat} {x y z : A.O} (h : A.cong k x y) (h' : A.cong k y z) : A.cong k x z := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨f + e, by grind⟩

theorem cong_mono {k k' : Nat} (hk : k' ≤ k) {x y : A.O} (h : A.cong k x y) : A.cong k' x y := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨A.nu ^ (k - k') * e, ?_⟩
  have : A.nu ^ k = A.nu ^ k' * A.nu ^ (k - k') := by
    rw [← Lean.Grind.Semiring.pow_add]; congr 1; omega
  rw [this]; grind

/-- a congruence mod `ν^k` of units multiplies to one mod `ν^(k+j)` by `ν^j` -/
theorem cong_shift {k j : Nat} {x y : A.O} (h : A.cong k x y) :
    A.cong (k + j) (A.nu ^ j * x) (A.nu ^ j * y) := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e, ?_⟩
  rw [Lean.Grind.Semiring.pow_add]; grind

/-- squaring gains two digits: `(y + ν⁸e)² = y² + ν¹⁰(ν⁶e² - ye)` -/
theorem cong_sq {x y : A.O} (h : A.cong 8 x y) : A.cong 10 (x * x) (y * y) := by
  obtain ⟨e, rfl⟩ := h
  have := A.nu_sq
  exact ⟨A.nu ^ 6 * e * e - y * e, by grind⟩

/-- `ν^k (q₀ + q₁ν) = emb x - emb (rd k x)` at the precisions used -/
theorem cong_rd (k : Nat) (hk : k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 8 ∨ k = 10) (x : Zn) :
    A.cong k (A.emb x) (A.emb (rd k x)) := by
  have hn := A.nu_sq
  have ea := congrArg (fun n : Int => (n : A.O)) (Int.mul_ediv_add_emod x.a (2 ^ ((k + 1) / 2)))
  have eb := congrArg (fun n : Int => (n : A.O)) (Int.mul_ediv_add_emod x.b (2 ^ (k / 2)))
  simp only [emb, rd]
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · refine ⟨((x.b / 1 : Int) : A.O) - ((x.a / 2 : Int) : A.O) * A.nu, ?_⟩
    simp at ea eb; grind
  · refine ⟨((x.a / 4 : Int) : A.O) + ((x.b / 4 : Int) : A.O) * A.nu, ?_⟩
    simp at ea eb; grind
  · refine ⟨((x.b / 4 : Int) : A.O) - ((x.a / 8 : Int) : A.O) * A.nu, ?_⟩
    simp at ea eb; grind
  · refine ⟨((x.a / 16 : Int) : A.O) + ((x.b / 16 : Int) : A.O) * A.nu, ?_⟩
    simp at ea eb; grind
  · refine ⟨-((x.a / 32 : Int) : A.O) - ((x.b / 32 : Int) : A.O) * A.nu, ?_⟩
    simp at ea eb; grind

end Adic

open Adic

/-- the facts used about `K_ν` and `L_w` -/
structure Local (A : Adic) where
  /-- the residue mod `ν^k`, as a canonical pair -/
  red : Nat → A.O → Zn
  /-- reduction of the image of `ℤ[ν]` -/
  red_emb : ∀ k x, red k (A.emb x) = rd k x
  /-- reduction kills `ν^k𝒪` -/
  red_cong : ∀ k x y, A.cong k x y → red k x = red k y
  /-- every element is its residue plus `ν^k𝒪` -/
  lift : ∀ k x, A.cong k x (A.emb (red k x))
  /-- `𝒪` is a domain -/
  mul_ne_zero : ∀ x y : A.O, x ≠ 0 → y ≠ 0 → x * y ≠ 0
  /-- units are invertible -/
  inv : ∀ u, isUnit (red 1 u) = true → ∃ v, u * v = 1
  /-- **Hensel's lemma for square roots**, from the local square theorem (`1 + 4ν𝒪 ⊂ 𝒪*²`, O'Meara,
  *Introduction to Quadratic Forms*, 63:1): a unit `u ≡ t² (mod ν^k)`, `k ≥ 5`, has a root `≡ t (mod ν^(k-2))` -/
  hensel : ∀ (k : Nat) (u : A.O) (t : Zn), 5 ≤ k → isUnit t = true → red k u = rd k (t * t) →
    ∃ r, r * r = u ∧ A.cong (k - 2) r (A.emb t)
  /-- the Hilbert symbol of `K_ν` -/
  hil : A.O → A.O → Int
  /-- symmetry (Serre, *A Course in Arithmetic*, III.1.1, Proposition 2) -/
  hil_symm : ∀ x y, hil x y = hil y x
  /-- multiplicativity (Serre, III.1.1, Proposition 2 and III.2.2, Theorem 2) -/
  hil_mul : ∀ a x y, a ≠ 0 → x ≠ 0 → y ≠ 0 → hil a (x * y) = hil a x * hil a y
  /-- `(a, -a) = 1` (Serre, III.1.1, Proposition 2) -/
  hil_neg : ∀ a, a ≠ 0 → hil a (-a) = 1
  /-- **the criterion on units**: for `a = ±ν` and a unit `u`, `(a, u) = 1` exactly when `u ≡ z² - ay² (mod ν⁵)`,
  `z` mod `ν³` and `y` mod `ν²`. It stands for the definition of the Hilbert symbol (`(a, u) = 1` iff `u` is a
  norm from `K_ν(√a)`), the local square theorem (O'Meara 63:1, with `4ν = ν⁵` up to a unit), and the reduction:
  `z² mod ν⁵` depends on `z mod ν³`, and `ay² mod ν⁵` on `y mod ν²` as `ν ∣ a`. -/
  hil_unit : ∀ (a : Zn) (u : A.O), (a = Zn.nu ∨ a = -Zn.nu) → isUnit (red 1 u) = true →
    hil (A.emb a) u = critK a (red 5 u)
  /-- the Hilbert symbol `(σ, β)_w` of `L_w`, `σ² = εν`, at `β = b₀ + b₁σ` -/
  hilL : Int → A.O → A.O → Int
  /-- **the criterion in `L_w`**: for a unit `β`, `(σ, β)_w = 1` exactly when `β ≡ x² - σy² (mod σ⁹)`, with `x mod σ⁵`
  and `y mod σ⁴` (`Lw.lean`). It stands for the definition of the Hilbert symbol, the local square theorem in `L_w`
  (O'Meara 63:1, with `4σ = σ⁹` up to a unit), and the same reduction. -/
  hilL_unit : ∀ (ε : Int) (b0 b1 : A.O), (ε = 1 ∨ ε = -1) → isUnit (red 1 b0) = true →
    hilL ε b0 b1 = critL ε (red 5 b0) (red 4 b1)

end ThetaLaws.Pairing
