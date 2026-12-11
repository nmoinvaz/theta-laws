import ThetaLaws.Eisenstein

/-!
# The Poisson setup at a prime, and at `p = 13`

`β₀ = (b + √-3)/2 = (b + 1)/2 + ω` and `γ₀ = β₀/q̄`. Whenever `q̄ γ₀ = β₀`, the pair `{q, γ₀}` is a basis
of `ℤ[ω]` and `Tr(q̄ γ₀) = b` is odd, so `parity_odd` and `parity_even` apply at every prime.
-/

namespace ThetaLaws

open ZW

/-- `β₀ = (b + √-3)/2`, with `√-3 = 1 + 2ω` -/
def beta0 (b : Int) : ZW := ⟨(b + 1) / 2, 1⟩

/-- If `q̄ g = β₀` for odd `b`, then `Tr(q̄ g) = b` and `{q, g}` has determinant 1. -/
theorem basis_of_beta0 (q g : ZW) (b : Int) (hb : b % 2 = 1) (h : conj q * g = beta0 b) :
    tr (conj q * g) = b ∧ q.a * g.b - q.b * g.a = 1 := by
  constructor
  · rw [h]; simp only [tr, beta0]; omega
  · rw [← conj_mul_b, h]; rfl

/-! ## `p = 13` (statement 9) -/

/-- `b = 9` does not satisfy `b² ≡ -3 (mod 4·13²)` -/
theorem b9_fails : (9 * 9 + 3 : Int) % (4 * 13 * 13) ≠ 0 := by decide

/-- the odd `b < 4·13²` with `b² ≡ -3 (mod 4·13²)`; `laws/ringclass.py` picks `b = 45` -/
theorem b13 : (List.range (4 * 13 * 13)).filter (fun b => b % 2 = 1 ∧ (b * b + 3) % (4 * 13 * 13) = 0) =
    [45, 293, 383, 631] := by
  decide +kernel

def q13 : ZW := ⟨4, 1⟩
def g13 : ZW := ⟨7, 2⟩

/-- `q = 4 + ω` has norm 13, `q̄ γ₀ = β₀ = 23 + ω` with `γ₀ = 7 + 2ω`, `Tr(β₀) = 45 = b`, `{q, γ₀}` is a basis,
and `q̄² ∣ β₀` with quotient `2 + ω`, so `q² ∣ (b - √-3)/2` as in `laws/ringclass.py`. -/
theorem setup13 :
    (45 * 45 + 3) % (4 * 13 * 13) = 0 ∧ norm q13 = 13 ∧ conj q13 * g13 = beta0 45 ∧
      tr (conj q13 * g13) = 45 ∧ q13.a * g13.b - q13.b * g13.a = 1 ∧
      conj q13 * conj q13 * ⟨2, 1⟩ = beta0 45 ∧ norm g13 = 3 * 13 := by
  decide

/-- statement 2 at `p = 13`: for odd `m`, `(N(mq + 2tγ₀) - 13)/2 ≡ t (mod 2)` -/
theorem parity_odd13 (m t : Int) (hm : m % 2 = 1) :
    (norm (m • q13 + (2 * t) • g13) - 13) % 2 = 0 ∧
      ((norm (m • q13 + (2 * t) • g13) - 13) / 2) % 2 = t % 2 :=
  parity_odd q13 g13 m t 13 (by decide) hm (by decide)

/-- statement 3 at `p = 13`: `m'q + tγ₀ ∈ 2ℤ[ω] ∪ (q + 2ℤ[ω])` iff `t` is even -/
theorem parity_even13 (m t : Int) :
    (In2 (m • q13 + t • g13) ∨ In2 (m • q13 + t • g13 - q13)) ↔ t % 2 = 0 :=
  parity_even q13 g13 m t (by decide)

end ThetaLaws
