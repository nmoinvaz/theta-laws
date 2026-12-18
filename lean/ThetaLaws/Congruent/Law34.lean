import ThetaLaws.Congruent.Symbols

/-!
# Laws (3) and (4) at primes: the symbol identities

`proofs/congruent-hexagonal.md`, "## Laws (3) and (4) are equivalent at primes". After Matthews's formula and Gauss's
lemma, (4) ⇔ (3) comes down to two identities of quartic residue symbols at a primary prime `π` of norm
`p ≡ 1 (mod 4)`, with `ζ₈^{(p-1)/2} = (ζ₈²)^{(p-1)/4} = i^{(p-1)/4}`:

* odd: `(i/π)₄ = (2i/π)₄ ζ₈^{(p-1)/2} ((1-i)/π)₂ (2/p)`;
* even: `(-2/π)₄ = (2i/π)₂ ζ₈^{(p-1)/2} ((1-i)/π)₂ (2/p)`,

where `(α/π)₂ = (α/π)₄²`. Both follow from `2i = -(1-i)²`, `-2 = i³(1-i)²`, `(i/π)₄ = i^{(p-1)/4}` and
`(-1)^{(p-1)/4} (2/p) = 1`.
-/

namespace ThetaLaws.Congruent

namespace GI

/-- `x^k` -/
def npow (x : GI) : Nat → GI
  | 0 => ofInt 1
  | k + 1 => npow x k * x

instance : NatPow GI := ⟨npow⟩

theorem pow_succ (x : GI) (k : Nat) : x ^ (k + 1) = x ^ k * x := rfl

theorem mul_assoc (x y z : GI) : x * y * z = x * (y * z) := by
  apply ext' <;> simp only [mul_re, mul_im] <;> grind

/-- `i^(4q + r) = i^r` -/
theorem I_pow_mod (q r : Nat) : I ^ (4 * q + r) = I ^ r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4 * (q + 1) + r = (4 * q + r) + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, pow_succ,
      mul_assoc, mul_assoc, mul_assoc, show I * (I * (I * I)) = ofInt 1 by decide, ih]
    apply ext' <;> simp [ofInt]

theorem I_pow (k : Nat) : I ^ k = I ^ (k % 4) := by
  conv => lhs; rw [← Nat.div_add_mod k 4]
  exact I_pow_mod _ _

end GI

open GI in
/-- **The quartic residue symbol `(α/π)₄` of `ℤ[i]`** at a primary prime `π` of norm `p ≡ 1 (mod 4)` (Ireland and
Rosen, Ch. 9, §8): the power `i^k ≡ α^{(p-1)/4} (mod π)`. It is multiplicative, `(i/π)₄ = i^{(p-1)/4}`, and on
rational `a` its square is `(a/p)`. -/
structure QSym (S : Jacobi) (π : GI) where
  χ : GI → GI
  norm4 : π.norm % 4 = 1
  mul : ∀ α β, χ (α * β) = χ α * χ β
  unit_i : χ I = I ^ ((π.norm.natAbs - 1) / 4)
  rat_sq : ∀ a : Int, χ (ofInt a) * χ (ofInt a) = ofInt (S.J a π.norm.natAbs)

namespace QSym

open GI

variable {S : Jacobi} {π : GI}

/-- `(-1)^{(p-1)/4} (2/p) = 1`: `(2/p) = 1` exactly when `p ≡ 1 (mod 8)` -/
theorem two_supp (Q : QSym S π) :
    S.J 2 π.norm.natAbs = if (π.norm.natAbs - 1) / 4 % 2 = 0 then 1 else -1 := by
  have := Q.norm4; have := π.norm_nonneg
  rw [S.two _ (by omega)]
  by_cases h : (π.norm.natAbs - 1) / 4 % 2 = 0
  · simp only [h, ↓reduceIte, show π.norm.natAbs % 8 = 1 by omega, true_or]
  · simp only [h, ↓reduceIte, show π.norm.natAbs % 8 = 5 by omega]; decide

/-- `(1-i)⁴ = -4` makes `((1-i)/π)₄⁴ = (i/π)₄² (2/p)` -/
theorem one_sub_i_four (Q : QSym S π) :
    Q.χ ⟨1, -1⟩ * Q.χ ⟨1, -1⟩ * (Q.χ ⟨1, -1⟩ * Q.χ ⟨1, -1⟩) =
      Q.χ I * Q.χ I * ofInt (S.J 2 π.norm.natAbs) := by
  rw [← Q.rat_sq]; simp only [← Q.mul]; congr 1

/-- `(2i/π)₂ = (2/p) (-1)^{(p-1)/4}`, with `(-1)^{(p-1)/4} = i^{(p-1)/2}` -/
theorem two_i (Q : QSym S π) :
    Q.χ ⟨0, 2⟩ * Q.χ ⟨0, 2⟩ = ofInt (S.J 2 π.norm.natAbs) * (Q.χ I * Q.χ I) := by
  have h : Q.χ ⟨0, 2⟩ = Q.χ ⟨1, 1⟩ * Q.χ ⟨1, 1⟩ := by rw [← Q.mul]; congr 1
  have h2 : Q.χ ⟨1, 1⟩ * Q.χ ⟨1, 1⟩ * (Q.χ ⟨1, 1⟩ * Q.χ ⟨1, 1⟩) = Q.χ I * Q.χ I * ofInt (S.J 2 π.norm.natAbs) := by
    rw [← Q.rat_sq]; simp only [← Q.mul]; congr 1
  rw [h, h2]; apply ext' <;> simp only [mul_re, mul_im, ofInt] <;> grind

/-- **(4) ⇔ (3), odd**: `(i/π)₄ = (2i/π)₄ i^{(p-1)/4} ((1-i)/π)₂ (2/p)` -/
theorem odd (Q : QSym S π) :
    Q.χ I = Q.χ ⟨0, 2⟩ * I ^ ((π.norm.natAbs - 1) / 4) * (Q.χ ⟨1, -1⟩ * Q.χ ⟨1, -1⟩) *
      ofInt (S.J 2 π.norm.natAbs) := by
  have h2i : Q.χ ⟨0, 2⟩ = Q.χ ⟨-1, 0⟩ * (Q.χ ⟨1, -1⟩ * Q.χ ⟨1, -1⟩) := by
    simp only [← Q.mul]; congr 1
  have hm1 : Q.χ ⟨-1, 0⟩ = Q.χ I * Q.χ I := by rw [← Q.mul]; congr 1
  have h4 := Q.one_sub_i_four
  rw [hm1] at h2i
  rw [h2i, ← Q.unit_i, Q.two_supp]
  rw [Q.unit_i, I_pow] at h4 ⊢
  rw [Q.two_supp] at h4
  generalize Q.χ ⟨1, -1⟩ = c at h4 ⊢
  obtain ⟨a, b⟩ := c
  have hk := Nat.mod_lt ((π.norm.natAbs - 1) / 4) (show 4 > 0 by decide)
  have hk2 : (π.norm.natAbs - 1) / 4 % 2 = (π.norm.natAbs - 1) / 4 % 4 % 2 := by omega
  rw [hk2] at h4 ⊢
  generalize (π.norm.natAbs - 1) / 4 % 4 = r at hk h4 ⊢
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with h | h | h | h <;> subst h <;>
    simp only [show I ^ 0 = ofInt 1 from rfl, show I ^ 1 = I by decide, show I ^ 2 = ⟨-1, 0⟩ by decide,
      show I ^ 3 = ⟨0, -1⟩ by decide, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte] at h4 ⊢ <;>
    apply ext' <;> have h4r := congrArg GI.re h4 <;> have h4i := congrArg GI.im h4 <;>
    simp only [mul_re, mul_im, ofInt, I] at h4r h4i ⊢ <;> grind

/-- **(4) ⇔ (3), even**: `(-2/π)₄ = (2i/π)₂ i^{(p-1)/4} ((1-i)/π)₂ (2/p)` -/
theorem even (Q : QSym S π) :
    Q.χ (ofInt (-2)) = Q.χ ⟨0, 2⟩ * Q.χ ⟨0, 2⟩ * I ^ ((π.norm.natAbs - 1) / 4) * (Q.χ ⟨1, -1⟩ * Q.χ ⟨1, -1⟩) *
      ofInt (S.J 2 π.norm.natAbs) := by
  have hm2 : Q.χ (ofInt (-2)) = Q.χ I * Q.χ I * Q.χ I * (Q.χ ⟨1, -1⟩ * Q.χ ⟨1, -1⟩) := by
    simp only [← Q.mul]; congr 1
  have h2i : Q.χ ⟨0, 2⟩ = Q.χ ⟨-1, 0⟩ * (Q.χ ⟨1, -1⟩ * Q.χ ⟨1, -1⟩) := by
    simp only [← Q.mul]; congr 1
  have hm1 : Q.χ ⟨-1, 0⟩ = Q.χ I * Q.χ I := by rw [← Q.mul]; congr 1
  have h4 := Q.one_sub_i_four
  rw [hm1] at h2i
  rw [hm2, h2i, Q.two_supp]
  rw [Q.unit_i, I_pow] at h4 ⊢
  rw [Q.two_supp] at h4
  generalize Q.χ ⟨1, -1⟩ = c at h4 ⊢
  obtain ⟨a, b⟩ := c
  have hk := Nat.mod_lt ((π.norm.natAbs - 1) / 4) (show 4 > 0 by decide)
  have hk2 : (π.norm.natAbs - 1) / 4 % 2 = (π.norm.natAbs - 1) / 4 % 4 % 2 := by omega
  rw [hk2] at h4 ⊢
  generalize (π.norm.natAbs - 1) / 4 % 4 = r at hk h4 ⊢
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with h | h | h | h <;> subst h <;>
    simp only [show I ^ 0 = ofInt 1 from rfl, show I ^ 1 = I by decide, show I ^ 2 = ⟨-1, 0⟩ by decide,
      show I ^ 3 = ⟨0, -1⟩ by decide, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte] at h4 ⊢ <;>
    apply ext' <;> have h4r := congrArg GI.re h4 <;> have h4i := congrArg GI.im h4 <;>
    simp only [mul_re, mul_im, ofInt, I] at h4r h4i ⊢ <;> grind

end QSym

end ThetaLaws.Congruent
