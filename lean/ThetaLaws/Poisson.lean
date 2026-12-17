import ThetaLaws.Eisenstein

/-!
# The Poisson step: setup, phase, and the instance `p = 13`

`β₀ = (b + √-3)/2 = (b + 1)/2 + ω` and `γ₀ = β₀/q̄`. Whenever `q̄ γ₀ = β₀`, the pair `{q, γ₀}` is a basis
of `ℤ[ω]` and `Tr(q̄ γ₀) = b` is odd, so `parity_odd` and `parity_even` apply at every prime. The Poisson sum
carries the phase `e^{πi htm/p}`; `poisson_phase` turns it into `e^{πi (1-2x)(N(γ) - pm²)/(6p)}` term by term.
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

/-! ## The phase -/

/-- `h/b ≡ (1 - 2x)/3 (mod p)`, in `ℤ[ω]/q`, a field where `ω ≡ w` and `b ≡ √-3 = 2w + 1`: from
`u = (x + w²)/(x + w)` and `h = (1 + u)/(1 - u)`, `3h = (1 - 2x) b`. It holds in any commutative ring. -/
theorem h_over_b {R : Type} [Lean.Grind.CommRing R] (w x u h : R) (hw : w * w + w + 1 = 0)
    (hu : u * (x + w) = x + w * w) (hh : h * (1 - u) = 1 + u) :
    3 * h = (1 - 2 * x) * (2 * w + 1) := by
  grind

/-- a multiple of 6 and of `p` prime to 6 is a multiple of `6p` -/
theorem emod_six_mul (X p : Int) (h6 : X % 6 = 0) (hp : X % p = 0) (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) :
    X % (6 * p) = 0 := by
  have e1 : X = p * (X / p) := (Int.mul_ediv_cancel_of_emod_eq_zero hp).symm
  generalize X / p = Y at e1
  subst e1
  have hY : (p * Y) % 6 = ((p % 6) * (Y % 6)) % 6 := Int.mul_emod p Y 6
  have hY6 : Y % 6 = 0 := by
    have : p % 6 = 1 ∨ p % 6 = 5 := by omega
    rcases this with h | h <;> rw [h] at hY <;> omega
  have : Y = 6 * (Y / 6) := by omega
  rw [this, show p * (6 * (Y / 6)) = (6 * p) * (Y / 6) by grind]
  exact Int.mul_emod_right _ _

/-- The phase term by term. Let `N(q) = p` prime to 6, `Tr(q̄ γ₀) = b` odd, `p ∣ N(γ₀)`, `h` odd with
`3h ≡ (1 - 2x) b (mod p)` and `x ≡ 2 (mod 3)`. Then for every `m, t`, with `γ = mq + 2tγ₀`,
`htm/p - (1 - 2x)(N(γ) - pm²)/(6p)` is an even integer, that is `12p ∣ 6htm - (1 - 2x)(N(γ) - pm²)`. -/
theorem poisson_phase (q g : ZW) (p h b x m t : Int) (hq : norm q = p) (htr : tr (conj q * g) = b)
    (hN0 : norm g % p = 0) (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (hh : h % 2 = 1) (hb : b % 2 = 1)
    (hx : x % 3 = 2) (hhb : (3 * h - (1 - 2 * x) * b) % p = 0) :
    (6 * h * t * m - (1 - 2 * x) * (norm (m • q + (2 * t) • g) - p * m * m)) % (12 * p) = 0 := by
  rw [norm_comb, hq, htr]
  generalize norm g = N0 at hN0
  have hL := (Int.mul_ediv_cancel_of_emod_eq_zero hhb).symm
  generalize (3 * h - (1 - 2 * x) * b) / p = L at hL
  have hN := (Int.mul_ediv_cancel_of_emod_eq_zero hN0).symm
  generalize N0 / p = N1 at hN
  subst hN
  obtain ⟨H, rfl⟩ : ∃ H, h = 2 * H + 1 := ⟨h / 2, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = 2 * B + 1 := ⟨b / 2, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, x = 3 * Y + 2 := ⟨x / 3, by omega⟩
  have e2 : 6 * (2 * H + 1) * t * m - (1 - 2 * (3 * Y + 2)) * (m * m * p + 2 * m * t * (2 * B + 1) +
      4 * (t * t) * (p * N1) - p * m * m) =
      2 * (6 * (m * t * (H + B + 1 + 2 * Y * B + Y) + t * t * (1 + 2 * Y) * (p * N1))) := by
    grind
  have ep : 6 * (m * t * (H + B + 1 + 2 * Y * B + Y) + t * t * (1 + 2 * Y) * (p * N1)) =
      p * (m * t * L + 6 * t * t * (1 + 2 * Y) * N1) := by
    grind
  have h6p := emod_six_mul (6 * (m * t * (H + B + 1 + 2 * Y * B + Y) + t * t * (1 + 2 * Y) * (p * N1))) p
    (Int.mul_emod_right _ _) (by rw [ep]; exact Int.mul_emod_right _ _) hp2 hp3
  rw [e2]
  have hK := (Int.mul_ediv_cancel_of_emod_eq_zero h6p).symm
  generalize (6 * (m * t * (H + B + 1 + 2 * Y * B + Y) + t * t * (1 + 2 * Y) * (p * N1))) / (6 * p) = K at hK
  rw [hK, show 2 * (6 * p * K) = (12 * p) * K by grind]
  exact Int.mul_emod_right _ _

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

/-- `poisson_phase` at `p = 13`: `h = 7` and `x = 2` meet its hypotheses, as `3·7 + 3·45 = 12·13` -/
theorem poisson_phase13 (m t : Int) :
    (6 * 7 * t * m - (1 - 2 * 2) * (norm (m • q13 + (2 * t) • g13) - 13 * m * m)) % (12 * 13) = 0 :=
  poisson_phase q13 g13 13 7 45 2 m t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `h_over_b` in `𝔽₁₃`: `w = 3`, `x = 2`, `u = 10`, `h = 6` -/
theorem h_over_b13 : 3 * (6 : Fin 13) = (1 - 2 * 2) * (2 * 3 + 1) :=
  h_over_b (3 : Fin 13) 2 10 6 (by decide) (by decide) (by decide)

end ThetaLaws
