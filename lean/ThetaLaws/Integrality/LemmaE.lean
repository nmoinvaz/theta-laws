import ThetaLaws.Integrality.Basic

/-!
# Lemma E: the algebra of the torsion formula

`proofs/congruences-4.md`, Lemma E. The telescoping `E_1(Q) = -(1/N) Σ_{i=1}^{N-2} A(iQ, Q)`, and
`A(u, v) = μ (λ'(u, v) + a'_1/2)` from `℘ = x + b_2/12` and `℘' = 2y + a_1 x + a_3`, as identities of rational
functions. The analytic inputs are hypotheses: the first formula of Lemma E ([Rubin, Proposition 7.15]),
the additivity of the last two terms of `E_1` ([Rubin, Proposition 7.12]), and the identity
`A(u, v) = (℘'(u) - ℘'(v))/(2(℘(u) - ℘(v)))` (Liouville).
-/

namespace ThetaLaws.Integrality.LemmaE

open Lean.Grind ThetaLaws.Integrality

variable {F : Type} [CommRing F]
attribute [local instance] Semiring.natCast

theorem lsum_append : ∀ l₁ l₂ : List F, (l₁ ++ l₂).sum = l₁.sum + l₂.sum
  | [], l₂ => by simp only [List.nil_append, List.sum_nil]; grind
  | x :: l₁, l₂ => by simp only [List.cons_append, List.sum_cons, lsum_append l₁ l₂]; grind

/-- `E_1((k+1)Q) = (k+1) E_1(Q) + Σ_{i=1}^{k} A(iQ, Q)`, from `E_1(u + Q) = E_1(u) + E_1(Q) + A(u, Q)` -/
theorem telescope (E A : Nat → F) (cocycle : ∀ i, E (i + 1) = E i + E 1 + A i) :
    ∀ k, E (k + 1) = ((k + 1 : Nat) : F) * E 1 + ((List.range k).map (fun i => A (i + 1))).sum
  | 0 => by simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add, Semiring.natCast_one]; grind
  | k + 1 => by
    rw [cocycle (k + 1), telescope E A cocycle k, List.range_succ, List.map_append, lsum_append,
      Semiring.natCast_succ (k + 1)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    grind

/-- **Lemma E, the telescoping.** For `Q` of order `N ≥ 2`, with `E i = E_1(iQ)` and `A i = A(iQ, Q)`: the cocycle
(`rubin_7_12`: `E_1(z) = ζ(z) - s_2 z - z̄/𝒜` with its last two terms additive) and `E_1((N-1)Q) = E_1(-Q) = -E_1(Q)`
(`odd_periodic`) give `N E_1(Q) = -Σ_{i=1}^{N-2} A(iQ, Q)`. -/
theorem telescoping {N : Nat} (hN : 2 ≤ N) (E A : Nat → F) (rubin_7_12 : ∀ i, E (i + 1) = E i + E 1 + A i)
    (odd_periodic : E (N - 1) = -E 1) :
    (N : F) * E 1 = -((List.range (N - 2)).map (fun i => A (i + 1))).sum := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have h := telescope E A rubin_7_12 M
  rw [show M + 2 - 1 = M + 1 by omega] at odd_periodic
  rw [show M + 2 - 2 = M by omega, show M + 2 = (M + 1) + 1 by omega, Semiring.natCast_succ (M + 1)]
  rw [odd_periodic] at h
  generalize ((List.range M).map (fun i => A (i + 1))).sum = S at h ⊢
  generalize ((M + 1 : Nat) : F) = K at h ⊢
  grind

/-- **Lemma E, the chord.** With `℘ = x + b_2/12` and `℘' = 2y + a_1 x + a_3` [AEC, III.1 and VI.3] at two points
with `x_1 ≠ x_2`, and `λ` the chord slope, `(℘'(u) - ℘'(v))/(2(℘(u) - ℘(v))) = λ + a_1/2`. -/
theorem chord (x1 y1 x2 y2 a1 a3 b2 h12 h2 di lam : F) (h2_ : 2 * h2 = 1)
    (hd : ((x1 + b2 * h12) - (x2 + b2 * h12)) * di = 1) (slope : lam * (x1 - x2) = y1 - y2) :
    ((2 * y1 + a1 * x1 + a3) - (2 * y2 + a1 * x2 + a3)) * (h2 * di) = lam + a1 * h2 := by
  have hd' : (x1 - x2) * di = 1 := by rw [← hd]; grind
  have e : 2 * y1 + a1 * x1 + a3 - (2 * y2 + a1 * x2 + a3) = 2 * (lam * (x1 - x2)) + a1 * (x1 - x2) := by
    rw [slope]; grind
  have : ((2 * y1 + a1 * x1 + a3) - (2 * y2 + a1 * x2 + a3)) * (h2 * di)
      = (2 * h2) * lam * ((x1 - x2) * di) + a1 * h2 * ((x1 - x2) * di) := by
    rw [e]; grind
  rw [this, hd', h2_]; grind

/-- **Lemma E, the tangent.** With `℘'' = 6℘² - g_2/2`, `g_2 = c_4/12`, `c_4 = b_2² - 24 b_4`, `b_2 = a_1² + 4a_2`,
`b_4 = 2a_4 + a_1 a_3`, and `λ = (3x² + 2a_2 x + a_4 - a_1 y)/(2y + a_1 x + a_3)` the tangent slope off `E[2]`,
`℘''(u)/(2℘'(u)) = λ + a_1/2`. -/
theorem tangent (x y a1 a2 a3 a4 b2 b4 c4 h12 h2 Pi lam : F) (h2_ : 2 * h2 = 1) (h12_ : 12 * h12 = 1)
    (hb2 : b2 = a1 ^ 2 + 4 * a2) (hb4 : b4 = 2 * a4 + a1 * a3) (hc4 : c4 = b2 ^ 2 - 24 * b4)
    (hP : (2 * y + a1 * x + a3) * Pi = 1) (slope : lam = (3 * x ^ 2 + 2 * a2 * x + a4 - a1 * y) * Pi) :
    (6 * (x + b2 * h12) ^ 2 - c4 * h12 * h2) * (h2 * Pi) = lam + a1 * h2 := by
  have e1 : (6 : F) * h12 = h2 := by
    have : (6 : F) * h12 = 6 * h12 * (2 * h2) := by rw [h2_]; grind
    rw [this, show 6 * h12 * (2 * h2) = (12 * h12) * h2 by grind, h12_]; grind
  have e2 : (24 : F) * h12 * h2 = 1 := by
    rw [show (24 : F) * h12 * h2 = (12 * h12) * (2 * h2) by grind, h12_, h2_]; grind
  have key : 6 * (x + b2 * h12) ^ 2 - c4 * h12 * h2
      = 2 * (3 * x ^ 2 + 2 * a2 * x + a4 - a1 * y) + a1 * (2 * y + a1 * x + a3) := by
    have : 6 * (x + b2 * h12) ^ 2 - c4 * h12 * h2
        = 6 * x ^ 2 + (12 * h12) * b2 * x + b2 ^ 2 * h12 * ((6 * h12) - h2) + b4 * (24 * h12 * h2) := by
      rw [hc4]; grind
    rw [this, e1, e2, h12_, hb2, hb4]; grind
  rw [key, slope]
  generalize 3 * x ^ 2 + 2 * a2 * x + a4 - a1 * y = Q at *
  generalize 2 * y + a1 * x + a3 = P at *
  have : (2 * Q + a1 * P) * (h2 * Pi) = Q * Pi * (2 * h2) + a1 * h2 * (P * Pi) := by grind
  rw [this, h2_, hP]; grind

/-- **Lemma E, the model** [AEC, III.1]: on `y² + a_1 xy + a_3 y = x³ + a_2 x² + a_4 x + a_6`, `℘ = x + b_2/12` and
`℘' = 2y + a_1 x + a_3` satisfy `℘'² = 4℘³ - g_2 ℘ - g_3`, with `g_2 = c_4/12` and `g_3 = c_6/216`. -/
theorem weierstrass (x y a1 a2 a3 a4 a6 b2 b4 b6 c4 c6 h12 h216 : F) (h12_ : 12 * h12 = 1) (h216_ : 216 * h216 = 1)
    (hb2 : b2 = a1 ^ 2 + 4 * a2) (hb4 : b4 = 2 * a4 + a1 * a3) (hb6 : b6 = a3 ^ 2 + 4 * a6)
    (hc4 : c4 = b2 ^ 2 - 24 * b4) (hc6 : c6 = -b2 ^ 3 + 36 * b2 * b4 - 216 * b6)
    (curve : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) :
    (2 * y + a1 * x + a3) ^ 2
      = 4 * (x + b2 * h12) ^ 3 - c4 * h12 * (x + b2 * h12) - c6 * h216 := by
  have e1 : (2 * y + a1 * x + a3) ^ 2 = 4 * x ^ 3 + b2 * x ^ 2 + 2 * b4 * x + b6 := by
    rw [hb2, hb4, hb6]
    have : (2 * y + a1 * x + a3) ^ 2 = 4 * (y ^ 2 + a1 * x * y + a3 * y) + (a1 * x + a3) ^ 2 := by grind
    rw [this, curve]; grind
  rw [e1, hc4, hc6]
  have : (12 : F) * h12 = 1 := h12_
  have : (216 : F) * h216 = 1 := h216_
  have h3 : h12 ^ 3 * 1728 = 1 := by
    rw [show (1728 : F) = 12 ^ 3 by grind, ← CommSemiring.mul_pow, CommSemiring.mul_comm h12 12, h12_]; grind
  have h2' : h12 ^ 2 * 144 = 1 := by
    rw [show (144 : F) = 12 ^ 2 by grind, ← CommSemiring.mul_pow, CommSemiring.mul_comm h12 12, h12_]; grind
  have h216' : h216 = 8 * h12 ^ 3 := by
    have : h216 = h216 * (h12 ^ 3 * 1728) := by rw [h3]; grind
    rw [this, show h216 * (h12 ^ 3 * 1728) = (216 * h216) * (8 * h12 ^ 3) by grind, h216_]; grind
  rw [h216']
  grind

/-- **Lemma E, the sum.** With `Y_e = ½ Σ_t ξ'_e(t) E_1(tP)` (`rubin_7_15`), each `tP` of order `N` (`telescoping`
at each `t`), `A(itP, tP) = μ (λ'_{t,i} + a'_1/2)` (`slope`: Liouville, the scaling `ζ_{μΛ}(μz) = μ^{-1} ζ_Λ(z)` and
`chord` or `tangent`), and `Σ_t ξ'_e(t) = 0` (`xi_sum`, `ξ'_e` nontrivial):
`2N Y_e = -μ Σ_t ξ'_e(t) Σ_{i=1}^{N-2} λ'_{t,i}`, the `a'_1` terms summing to 0. This is the hypothesis
`lemmaE_slopes` of `TheoremI.part2_product`. -/
theorem lemmaE {T : Type} (ts : List T) {N : Nat} (hN : 2 ≤ N) (xi : T → F) (E A lam : T → Nat → F)
    (Y μ a1 h2 : F) (h2_ : 2 * h2 = 1)
    (rubin_7_15 : Y = h2 * (ts.map (fun t => xi t * E t 1)).sum)
    (rubin_7_12 : ∀ t i, E t (i + 1) = E t i + E t 1 + A t i) (odd_periodic : ∀ t, E t (N - 1) = -E t 1)
    (slope : ∀ t i, A t (i + 1) = μ * (lam t (i + 1) + a1 * h2))
    (xi_sum : (ts.map xi).sum = 0) :
    (2 * (N : F)) * Y = -(μ * (ts.map (fun t => xi t * ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum)).sum) := by
  have hE : ∀ t, (N : F) * E t 1 = -(μ * ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum
      + μ * a1 * h2 * ((N - 2 : Nat) : F)) := by
    intro t
    rw [telescoping hN (E t) (A t) (rubin_7_12 t) (odd_periodic t)]
    congr 1
    have : ∀ k, ((List.range k).map (fun i => A t (i + 1))).sum
        = μ * ((List.range k).map (fun i => lam t (i + 1))).sum + μ * a1 * h2 * (k : F) := by
      intro k
      induction k with
      | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Semiring.natCast_zero]; grind
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_append, lsum_append, lsum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [slope, Semiring.natCast_succ]
        grind
    exact this (N - 2)
  have hsum : ∀ l : List T, (2 * (N : F)) * (h2 * (l.map (fun t => xi t * E t 1)).sum)
      = -(μ * (l.map (fun t => xi t * ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum)).sum)
        - μ * a1 * h2 * ((N - 2 : Nat) : F) * (l.map xi).sum := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; grind
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons]
      have ht := hE t
      generalize ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum = St at ht ⊢
      generalize (l.map (fun t => xi t * E t 1)).sum = R at ih ⊢
      generalize (l.map (fun t => xi t * ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum)).sum = R' at ih ⊢
      generalize (l.map xi).sum = Rx at ih ⊢
      have : (2 * (N : F)) * (h2 * (xi t * E t 1 + R)) = (2 * h2) * xi t * ((N : F) * E t 1)
          + (2 * (N : F)) * (h2 * R) := by grind
      rw [this, ih, ht, h2_]
      grind
  rw [rubin_7_15, hsum ts, xi_sum]
  grind

end ThetaLaws.Integrality.LemmaE
