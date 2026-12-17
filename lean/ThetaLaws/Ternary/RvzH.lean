import ThetaLaws.Ternary.RvzF

/-!
# Lemma H of `rvz-twists.md`: Hermite and `∂`

Over a field `V` of characteristic 0 standing for `ℂ`. A theta series is a sum `Sm` over an index type `ι` of
`n ∈ ℤ + μ`, linear in its terms (`hom`). RVZ's `θ_{(p)}[μ; ν](z) = i^{-p} (2πy)^{-p/2} Σ_n H_p(n√(2πy)) e_n`, with
`e_n = e^{πi n² z + 2πi n ν}` and `s = √(2πy)`, is the hypothesis `defθ`, and `c = i^{-p}`. The cited facts are
hypotheses too:

* `herm`: `H_{2h}(x) = (-4)^h h! L_h^{-1/2}(x²)` and `H_{2h+1}(x) = 2(-4)^h h! x L_h^{1/2}(x²)` (RVZ, below (10)),
  with `fh = h!`;
* `rvz9`: RVZ (9) at weight `k`, for a series with exponents `N = n²/2`:
  `∂^h f = (-1)^h h! (4πy)^{-h} Σ a_N L_h^{k-1}(4πNy) q^N`; at `k = 3/2` it carries Jacobi's
  `Σ_{n ∈ ℤ + 1/2} n e^{πi n² z + πi n} = i η³(z)`;
* `hpar`, `he`: `H_p(-x) = (-1)^p H_p(x)`, and `e_{-n} = ±e_n`.
-/

namespace ThetaLaws.Ternary.Rvz

open Lean.Grind

variable {V : Type} [Field V]

omit [Field V] in
theorem neg_one_pow_sq [CommRing V] (h : Nat) : (-1 : V) ^ h * (-1) ^ h = 1 := by
  induction h with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem split_pows (h : Nat) (t : V) :
    (4 * t) ^ h = 2 ^ h * (2 * t) ^ h ∧ (-4 : V) ^ h = (-1) ^ h * 4 ^ h ∧ (-8 : V) ^ h = (-1) ^ h * 4 ^ h * 2 ^ h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← CommSemiring.mul_pow, show (2 : V) * (2 * t) = 4 * t by grind]
  · rw [← CommSemiring.mul_pow, show (-1 : V) * 4 = -4 by grind]
  · rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow, show (-1 : V) * 4 * 2 = -8 by grind]

/-- **Lemma H**, `p = 2h`: `θ_{(2h)}[μ; ν] = (-8)^h ∂^h f` for `f = Σ_{n ∈ ℤ + μ} e_n`, which is `θ₃`, `θ₂` or `θ₄` at
`(μ, ν) = (0, 0)`, `(1/2, 0)` or `(0, 1/2)`; `c = i^{-2h} = (-1)^h`. -/
theorem lemmaH_even [IsCharP V 0] {ι : Type} (Sm : (ι → V) → V)
    (hom : ∀ (c : V) (f : ι → V), Sm (fun j => c * f j) = c * Sm f)
    {pi y s fh θp dh : V} {h : Nat} (n e : ι → V) (Hp Lg : V → V)
    (hs : s * s = 2 * pi * y) (hy : 2 * pi * y ≠ 0)
    (defθ : θp * (2 * pi * y) ^ h = (-1) ^ h * Sm (fun j => Hp (n j * s) * e j))
    (herm : ∀ x, Hp x = (-4) ^ h * fh * Lg (x * x))
    (rvz9 : dh = (-1) ^ h * fh * ((4 * pi * y) ^ h)⁻¹ * Sm (fun j => Lg (2 * pi * (n j * n j) * y) * e j)) :
    θp = (-8) ^ h * dh := by
  have e1 : (fun j => Hp (n j * s) * e j) = fun j => (-4) ^ h * fh * (Lg (2 * pi * (n j * n j) * y) * e j) := by
    funext j
    rw [herm]
    have : n j * s * (n j * s) = 2 * pi * (n j * n j) * y := by grind
    rw [this]; grind
  rw [e1, hom] at defθ
  generalize Sm (fun j => Lg (2 * pi * (n j * n j) * y) * e j) = S at defθ rvz9
  have ⟨p1, p2, p3⟩ := split_pows (V := V) h (pi * y)
  have q1 : 4 * pi * y = 4 * (pi * y) := by grind
  have q2 : 2 * pi * y = 2 * (pi * y) := by grind
  rw [q1, p1] at rvz9
  rw [q2] at defθ hy
  rw [p2] at defθ
  rw [p3]
  have a2 := neg_one_pow_sq (V := V) h
  have hb : (2 : V) ^ h ≠ 0 := pow_ne two_ne h
  have ht : (2 * (pi * y)) ^ h ≠ 0 := pow_ne hy h
  generalize (-1 : V) ^ h = a at defθ rvz9 a2 ⊢
  generalize (2 : V) ^ h = b at rvz9 hb ⊢
  generalize (4 : V) ^ h = c at defθ ⊢
  generalize (2 * (pi * y)) ^ h = t at defθ rvz9 ht
  rw [rvz9]
  have : θp = a * (a * c * fh * S) * t⁻¹ := by
    rw [← defθ, Semiring.mul_assoc θp t, Field.mul_inv_cancel ht, Semiring.mul_one]
  rw [this]; grind

/-- **Lemma H**, `p = 2h + 1`, `(μ, ν) = (1/2, 1/2)`: `θ_{(2h+1)}[1/2; 1/2] = 2 (-8)^h ∂^h η³`. `c = i^{-2h-1}`, so
`c i = (-1)^h`; `rvz9` is RVZ (9) at weight 3/2 for `Σ n e_n q^{n²/2} = i η³`, with `dη = ∂^h η³`. -/
theorem lemmaH_odd [IsCharP V 0] {ι : Type} (Sm : (ι → V) → V)
    (hom : ∀ (c : V) (f : ι → V), Sm (fun j => c * f j) = c * Sm f)
    {pi y s fh θp dη i c : V} {h : Nat} (n e : ι → V) (Hp Lg : V → V)
    (hs : s * s = 2 * pi * y) (hy : 2 * pi * y ≠ 0) (hf : fh ≠ 0) (hc : c * i = (-1) ^ h)
    (defθ : θp * (2 * pi * y) ^ h * s = c * Sm (fun j => Hp (n j * s) * e j))
    (herm : ∀ x, Hp x = 2 * (-4) ^ h * fh * x * Lg (x * x))
    (rvz9 : i * dη = (-1) ^ h * fh * ((4 * pi * y) ^ h)⁻¹ *
      Sm (fun j => n j * Lg (2 * pi * (n j * n j) * y) * e j)) :
    θp = 2 * (-8) ^ h * dη := by
  have e1 : (fun j => Hp (n j * s) * e j) =
      fun j => 2 * (-4) ^ h * fh * s * (n j * Lg (2 * pi * (n j * n j) * y) * e j) := by
    funext j
    rw [herm]
    have : n j * s * (n j * s) = 2 * pi * (n j * n j) * y := by grind
    rw [this]; grind
  rw [e1, hom] at defθ
  generalize Sm (fun j => n j * Lg (2 * pi * (n j * n j) * y) * e j) = S at defθ rvz9
  have ⟨p1, p2, p3⟩ := split_pows (V := V) h (pi * y)
  have q1 : 4 * pi * y = 4 * (pi * y) := by grind
  have q2 : 2 * pi * y = 2 * (pi * y) := by grind
  rw [q1, p1] at rvz9
  rw [q2] at defθ hy
  rw [p2] at defθ
  rw [p3]
  have a2 := neg_one_pow_sq (V := V) h
  have hb : (2 : V) ^ h ≠ 0 := pow_ne two_ne h
  have ht : (2 * (pi * y)) ^ h ≠ 0 := pow_ne hy h
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; grind
  generalize (-1 : V) ^ h = a at defθ rvz9 a2 hc ⊢
  generalize (2 : V) ^ h = b at rvz9 hb ⊢
  generalize (4 : V) ^ h = d at defθ ⊢
  generalize (2 * (pi * y)) ^ h = t at defθ rvz9 ht
  have hS : S = i * dη * (b * t) * a * fh⁻¹ := by
    have hbt : b * t ≠ 0 := by
      intro h0
      have : b * t * (t⁻¹ * b⁻¹) = 1 := by
        rw [Semiring.mul_assoc, ← Semiring.mul_assoc t, Field.mul_inv_cancel ht, Semiring.one_mul,
          Field.mul_inv_cancel hb]
      rw [h0, Semiring.zero_mul] at this
      exact Field.zero_ne_one this
    rw [rvz9]
    have : a * fh * (b * t)⁻¹ * S * (b * t) * a * fh⁻¹ = (a * a) * (fh * fh⁻¹) * ((b * t) * (b * t)⁻¹) * S := by
      grind
    rw [this, a2, Field.mul_inv_cancel hf, Field.mul_inv_cancel hbt]; grind
  rw [hS] at defθ
  have k : θp * (t * s) = (2 * a * d * b * dη) * (t * s) := by
    have : c * (2 * (a * d) * fh * s * (i * dη * (b * t) * a * fh⁻¹)) =
        2 * (c * i) * (a * a) * d * (fh * fh⁻¹) * dη * b * (t * s) := by grind
    rw [Semiring.mul_assoc θp t s] at defθ
    rw [defθ, this, hc, Field.mul_inv_cancel hf]; grind
  have hts : t * s ≠ 0 := by
    intro h0
    have : t * s * (s⁻¹ * t⁻¹) = 1 := by
      rw [Semiring.mul_assoc, ← Semiring.mul_assoc s, Field.mul_inv_cancel hs0, Semiring.one_mul,
        Field.mul_inv_cancel ht]
    rw [h0, Semiring.zero_mul] at this
    exact Field.zero_ne_one this
  have := congrArg (· * (t * s)⁻¹) k
  simp only [Semiring.mul_assoc, Field.mul_inv_cancel hts, Semiring.mul_one] at this
  rw [this]; grind

/-- **Lemma H, the zeros**: the sum vanishes when `n ↦ -n` (the involution `σ` of the index) multiplies each term by
`ε δ = -1`, as `H_p(-x) = ε H_p(x)` and `e_{-n} = δ e_n`. That is odd `p` in the first three (`ε = -1`, `δ = 1`) and
even `p` at `(1/2, 1/2)` (`ε = 1`, `δ = -1`). -/
theorem lemmaH_vanish [IsCharP V 0] {ι : Type} (Sm : (ι → V) → V)
    (hom : ∀ (c : V) (f : ι → V), Sm (fun j => c * f j) = c * Sm f)
    (σ : ι → ι) (hσ : ∀ f : ι → V, Sm (fun j => f (σ j)) = Sm f)
    {s ε δ : V} (n e : ι → V) (Hp : V → V) (hn : ∀ j, n (σ j) = -n j) (hpar : ∀ x, Hp (-x) = ε * Hp x)
    (he : ∀ j, e (σ j) = δ * e j) (hεδ : ε * δ = -1) :
    Sm (fun j => Hp (n j * s) * e j) = 0 := by
  have k : Sm (fun j => Hp (n j * s) * e j) = -1 * Sm (fun j => Hp (n j * s) * e j) := by
    rw [← hom, ← hσ (fun j => Hp (n j * s) * e j)]
    congr 1; funext j
    rw [hn, he, show -n j * s = -(n j * s) by grind, hpar]
    rw [← hεδ]; grind
  have := two_ne (V := V)
  grind

/-- Lemma H squared, at a real point: `θ_{(2h)}² = 64^h (∂^h f)²` -/
theorem lemmaH_sq {θp d : V} {h : Nat} (H : θp = (-8) ^ h * d) : θp * θp = 64 ^ h * (d * d) := by
  rw [H]
  have : (64 : V) ^ h = (-8) ^ h * (-8) ^ h := by rw [← CommSemiring.mul_pow, show (-8 : V) * -8 = 64 by grind]
  rw [this]; grind

/-- Lemma H squared, at a real point: `θ_{(2h+1)}² = 4 · 64^h (∂^h η³)²` -/
theorem lemmaH_sq_odd {θp d : V} {h : Nat} (H : θp = 2 * (-8) ^ h * d) : θp * θp = 4 * 64 ^ h * (d * d) := by
  rw [H]
  have : (64 : V) ^ h = (-8) ^ h * (-8) ^ h := by rw [← CommSemiring.mul_pow, show (-8 : V) * -8 = 64 by grind]
  rw [this]; grind

end ThetaLaws.Ternary.Rvz
