/-!
# Integrality of `m_{n,j}` in (165): `proofs/sqrt-2-integrality.md`

Core Lean only. The cited theorems (the `q`-expansion principle, Shimura's period theorem, Shimura reciprocity) are
not formalized; this file checks the finite steps of Theorems 2 and 3 that are ours.

## Formalized

* `mod3_unit`: in any commutative ring where `3 = 0`, the congruence of (167) at `p = 3` and `n = 1`,
  `m(j + 2) = m(j)` for `j ≥ 1` (as `a₃ = -2 = 1`), with `m(0) = m(1) = 1` and `m(2) = -1`, gives `m(j)² = 1` at
  every `j`. So `m_{1,j} ≠ 0` and `L(φ_j, j + 1) ≠ 0` at `n = 1`, which Theorem 2 needs.
* `mod3_consistent`: the hypotheses hold in `𝔽₃`.
* `gauss_power`: `n^(2j+1) · (n s²) = (n^(j+1) s)²`, so `√(cond χ) n^(j+1/2)` is the rational `n^(j+1) s` when
  `cond χ = n s²`, `s = 1, 2`.
* `disc_point`, `disc_image`: with `b² + 2 = n² m`, the forms of `z₀ = (b + √-2)/(8n²)` and of `64n² z₀ = 8(b + √-2)`
  have discriminant `-512`.
* `odd_m`: at odd `b` and odd `n`, `m` is odd, so the form of `z₀` is primitive at 2.
-/

namespace ThetaLaws.Sqrt2.Law165Int

/-- `m(j)² = 1` from `m(j + 2) = m(j)` for `j ≥ 1` and the first three values, where `3 = 0` -/
theorem mod3_unit {R : Type} [Lean.Grind.CommRing R] (m : Nat → R) (h0 : m 0 = 1) (h1 : m 1 = 1)
    (h2 : m 2 = -1) (hs : ∀ j, 1 ≤ j → m (j + 2) = m j) : ∀ j, m j * m j = 1
  | 0 => by rw [h0]; grind
  | 1 => by rw [h1]; grind
  | 2 => by rw [h2]; grind
  | j + 3 => by
    rw [show j + 3 = (j + 1) + 2 by omega, hs (j + 1) (by omega)]
    exact mod3_unit m h0 h1 h2 hs (j + 1)

/-- the hypotheses of `mod3_unit` hold in `𝔽₃` with `3 = 0` and `0 ≠ 1` -/
theorem mod3_consistent : ∃ R : Type, ∃ _ : Lean.Grind.CommRing R, ∃ m : Nat → R,
    (0 : R) ≠ 1 ∧ (3 : R) = 0 ∧ m 0 = 1 ∧ m 1 = 1 ∧ m 2 = -1 ∧ ∀ j, 1 ≤ j → m (j + 2) = m j := by
  refine ⟨Fin 3, inferInstance, fun j => if j = 0 ∨ j % 2 = 1 then 1 else -1, by decide, by decide, rfl, rfl,
    rfl, ?_⟩
  intro j hj
  have : (j + 2 = 0 ∨ (j + 2) % 2 = 1) ↔ (j = 0 ∨ j % 2 = 1) := by omega
  simp only [this]

/-- `n^(2j+1) (n s²) = (n^(j+1) s)²` -/
theorem gauss_power (n s j : Nat) : n ^ (2 * j + 1) * (n * s ^ 2) = (n ^ (j + 1) * s) ^ 2 := by
  calc n ^ (2 * j + 1) * (n * s ^ 2) = n ^ (2 * j + 1) * n * s ^ 2 := by rw [Nat.mul_assoc]
    _ = n ^ ((j + 1) * 2) * s ^ 2 := by rw [← Nat.pow_succ, show (j + 1) * 2 = 2 * j + 1 + 1 by omega]
    _ = (n ^ (j + 1) * s) ^ 2 := by rw [Nat.pow_mul, Nat.mul_pow]

/-- the form `[64n², -16b, m]` of `z₀ = (b + √-2)/(8n²)` has discriminant `-512` when `b² + 2 = n² m` -/
theorem disc_point (b n m : Int) (h : b * b + 2 = n * n * m) :
    (16 * b) * (16 * b) - 4 * (64 * (n * n)) * m = -512 := by
  have : 4 * (64 * (n * n)) * m = 256 * (n * n * m) := by grind
  rw [this, ← h]
  grind

/-- the form `[1, -16b, 64b² + 128]` of `8(b + √-2)` has discriminant `-512` -/
theorem disc_image (b : Int) : (16 * b) * (16 * b) - 4 * 1 * (64 * (b * b) + 128) = -512 := by
  grind

/-- with `b` and `n` odd and `b² + 2 = n² m`, `m` is odd, so `gcd(64n², 16b, m)` has no factor 2 -/
theorem odd_m (b n m : Int) (hb : b % 2 = 1) (hn : n % 2 = 1) (h : b * b + 2 = n * n * m) : m % 2 = 1 := by
  have hb' : (b * b) % 2 = 1 := by
    rw [Int.mul_emod, hb]; decide
  have hn' : (n * n) % 2 = 1 := by
    rw [Int.mul_emod, hn]; decide
  have hl : (b * b + 2) % 2 = 1 := by omega
  rw [h, Int.mul_emod, hn'] at hl
  have : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases this with h0 | h1
  · rw [h0] at hl; exact absurd hl (by decide)
  · exact h1

end ThetaLaws.Sqrt2.Law165Int
