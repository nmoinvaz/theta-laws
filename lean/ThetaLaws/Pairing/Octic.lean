/-!
# The reciprocity step of (82)

`proofs/two-adic-2.md`, Section 10, *Reciprocity*. `𝔓` is a prime of `L = ℚ(σ)`, `σ⁴ = -2`, of degree 1 over
`p ≡ 9 (mod 16)`, so `σ ≡ r (mod 𝔓)` with `r⁴ ≡ -2 (mod p)`, and

  `(σ/𝔓) ≡ r^((p-1)/2) = (r⁴)^((p-1)/8) ≡ (-2)^((p-1)/8) = -2^((p-1)/8) ≡ -(2/p)₈ (mod p)`,

as `(p - 1)/8` is odd. Hilbert reciprocity in `L` then gives `(σ/𝔓) = (σ, β)_w`. The congruences are proved here;
Euler's criterion, the definition of `(2/p)₈` and Hilbert reciprocity are hypotheses; `OcticClassical.lean` models the first two for every prime `p ≡ 9 (mod 16)`.
-/

namespace ThetaLaws.Pairing

theorem dvd_pow_sub {p a b : Int} (h : p ∣ a - b) (n : Nat) : p ∣ a ^ n - b ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := h
    exact ⟨a * c + b ^ n * d, by rw [Int.pow_succ, Int.pow_succ]; grind⟩

theorem neg_two_pow_odd (k : Nat) : (-2 : Int) ^ (2 * k + 1) = -(2 ^ (2 * k + 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [e, Int.pow_succ, Int.pow_succ, Int.pow_succ (2 : Int), Int.pow_succ (2 : Int), ih]; grind

/-- **the octic step**: `r⁴ ≡ -2 (mod p)` and `p ≡ 9 (mod 16)` give `r^((p-1)/2) ≡ -2^((p-1)/8) (mod p)` -/
theorem octic_step (p : Nat) (r : Int) (hp : p % 16 = 9) (hr : (p : Int) ∣ r ^ 4 + 2) :
    (p : Int) ∣ r ^ ((p - 1) / 2) + 2 ^ ((p - 1) / 8) := by
  obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 8 = 2 * k + 1 := ⟨(p - 1) / 16, by omega⟩
  have e : (p - 1) / 2 = 4 * ((p - 1) / 8) := by omega
  rw [e, Int.pow_mul, hk]
  have h := dvd_pow_sub (show (p : Int) ∣ r ^ 4 - (-2) by rw [Int.sub_neg]; exact hr) (2 * k + 1)
  rwa [neg_two_pow_odd, Int.sub_neg] at h

/-- the symbols at `𝔓`: Euler's criterion and the octic symbol -/
structure SymbolsAtP (p : Nat) where
  /-- `σ mod 𝔓` in `𝔽_p`: `𝔓` has degree 1, as `𝔭` splits in `L` (two-adic-2.md, Section 10) -/
  r : Int
  hr : (p : Int) ∣ r ^ 4 + 2
  /-- `(σ/𝔓)` -/
  sigma : Int
  sigma_pm : sigma = 1 ∨ sigma = -1
  /-- **Euler's criterion** in `𝔽_p` (Ireland–Rosen, *A Classical Introduction to Modern Number Theory*,
  Proposition 5.1.2): `(σ/𝔓) ≡ σ^((p-1)/2) (mod 𝔓)` -/
  euler : (p : Int) ∣ sigma - r ^ ((p - 1) / 2)
  /-- `(2/p)₈` -/
  oct : Int
  oct_pm : oct = 1 ∨ oct = -1
  /-- **the octic residue symbol**, by definition (Lemmermeyer, *Reciprocity Laws*, Section 4.1, for the
  `n`-th power symbol): `(2/p)₈ ≡ 2^((p-1)/8) (mod p)`, a sign where `(2/p)₄ = 1`, as in class B -/
  oct_def : (p : Int) ∣ oct - 2 ^ ((p - 1) / 8)

/-- **`(σ/𝔓) = -(2/p)₈`** at `p ≡ 9 (mod 16)`. Formalized with the hypotheses of `SymbolsAtP`, standing for Euler's
criterion and the definition of `(2/p)₈`. -/
theorem sigma_symbol {p : Nat} (hp : p % 16 = 9) (S : SymbolsAtP p) : S.sigma = -S.oct := by
  have h1 := octic_step p S.r hp S.hr
  obtain ⟨c1, e1⟩ := h1
  obtain ⟨c2, e2⟩ := S.euler
  obtain ⟨c3, e3⟩ := S.oct_def
  have hs : (p : Int) ∣ S.sigma + S.oct := ⟨c1 + c2 + c3, by grind⟩
  have p9 : (9 : Int) ≤ p := by omega
  have : S.sigma + S.oct = 0 := by
    rcases S.sigma_pm with h | h <;> rcases S.oct_pm with h' | h' <;> rw [h, h'] at hs ⊢ <;>
      first
      | decide
      | exact absurd (Int.le_of_dvd (by decide) (show (p : Int) ∣ 2 from hs)) (by omega)
      | exact absurd (Int.le_of_dvd (by decide) (Int.dvd_neg.mp (show (p : Int) ∣ -2 from hs))) (by omega)
  omega

/-- **Hilbert reciprocity in `L`** for `(σ, β)`: the product over all places is 1 (O'Meara, *Introduction to
Quadratic Forms*, 71:18). `L` has no real place; at a finite place prime to `2σβ` both are units, so the symbol is 1;
at `𝔓` it is `(σ/𝔓)`, as `β` is a uniformizer there and `σ` a unit. -/
structure ReciprocityL (sigma : Int) where
  /-- `(σ, β)_𝔓`, `(σ, β)_w` and the product of the rest -/
  atP : Int
  atW : Int
  rest : Int
  product : atP * atW * rest = 1
  rest_one : rest = 1
  tame : atP = sigma

/-- `(σ/𝔓) = (σ, β)_w` -/
theorem sigma_eq_w {sigma : Int} (R : ReciprocityL sigma) (hs : sigma = 1 ∨ sigma = -1) : sigma = R.atW := by
  have := R.product
  rw [R.rest_one, R.tame] at this
  rcases hs with h | h <;> subst h <;> omega

end ThetaLaws.Pairing
