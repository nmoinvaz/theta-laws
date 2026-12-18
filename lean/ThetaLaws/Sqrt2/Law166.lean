/-!
# Laws (166) and (170) mod `p`: `proofs/sqrt-2-congruences.md`, "## Laws (166), (167) and (170) mod p at every n"

At an inert prime `p`, the proof gives `m(J + p + 1) ≡ (J + 1) C m(J)` mod `p` at every `n`, with `C = n m₁(p + 1)`,
and `m(p) ≡ 0`. This file derives the consequences in any commutative ring where `p = 0`. Core Lean only.

## Formalized

* `closed`: `m(j + t(p + 1)) = Cᵗ (j + 1) ⋯ (j + t) m(j)`.
* `vanish`: `m(j + t(p + 1)) = 0` when `j ≤ p ≤ j + t`, where the bound of (166) is positive.
* `ratio`: (170) where its bound is 0. With `R(J)` given by `R(J) (pt + 1) ⋯ (pt + j + t) = m(J)` for
  `J = j + t(p + 1)`, `j ≤ p`, as `R(J) = m(J) (pt)!/J!` is, `R(j + t(p + 1)) = Cᵗ R(j)` when `j + t < p` and
  `1, …, p − 1` are units.
* `law166_consistent`: the hypotheses on the ring hold in `𝔽₅`.

## Not formalized

The congruence `m(J + p + 1) ≡ (J + 1) C m(J)` and `m(p) ≡ 0`: Steps 1 and 2 are `Law172.lean`, the matrix that
takes `√-2` to the CM point is `law157_matrix` of `Law157.lean`, and the rest of the proof, the `q`-expansion
principle and Deuring's theorem at the CM points, is cited.
-/

namespace ThetaLaws.Sqrt2.Law166

variable {R : Type} [Lean.Grind.CommRing R]

attribute [local instance] Lean.Grind.Semiring.natCast

/-- `(a + 1)(a + 2) ⋯ (a + t)` in `R` -/
def rise (a : Nat) : Nat → R
  | 0 => 1
  | t + 1 => rise a t * ((a + t + 1 : Nat) : R)

/-- `a + t p ≡ a` where `p = 0` -/
theorem cast_add_mul (p : Nat) (hp : (p : R) = 0) (a t : Nat) : ((a + t * p : Nat) : R) = (a : R) := by
  rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul, hp]
  grind

/-- `m(j + t(p + 1)) = Cᵗ (j + 1) ⋯ (j + t) m(j)` -/
theorem closed (p : Nat) (hp : (p : R) = 0) (m : Nat → R) (C : R)
    (hs : ∀ J, m (J + p + 1) = ((J + 1 : Nat) : R) * C * m J) (j : Nat) :
    ∀ t, m (j + t * (p + 1)) = C ^ t * rise j t * m j
  | 0 => by
    rw [Nat.zero_mul, Nat.add_zero, Lean.Grind.Semiring.pow_zero, rise]
    grind
  | t + 1 => by
    have e : j + (t + 1) * (p + 1) = j + t * (p + 1) + p + 1 := by rw [Nat.succ_mul]; omega
    have c : ((j + t * (p + 1) + 1 : Nat) : R) = ((j + t + 1 : Nat) : R) := by
      rw [show j + t * (p + 1) + 1 = j + t + 1 + t * p by rw [Nat.mul_succ]; omega]
      exact cast_add_mul p hp _ t
    rw [e, hs, closed p hp m C hs j t, c, rise, Lean.Grind.Semiring.pow_succ]
    grind

/-- `(j + 1) ⋯ (j + t) = 0` when it has the factor `p` -/
theorem rise_eq_zero (p : Nat) (hp : (p : R) = 0) (j : Nat) :
    ∀ t, j < p → p ≤ j + t → rise j t = (0 : R)
  | 0, hj, h => absurd h (by omega)
  | t + 1, hj, h => by
    rw [rise]
    by_cases e : p = j + t + 1
    · rw [← e, hp]
      grind
    · rw [rise_eq_zero p hp j t hj (by omega)]
      grind

/-- `p` divides `m(J)` wherever the bound of (166) is positive -/
theorem vanish (p : Nat) (hp : (p : R) = 0) (m : Nat → R) (C : R)
    (hs : ∀ J, m (J + p + 1) = ((J + 1 : Nat) : R) * C * m J) (hmp : m p = 0)
    (j t : Nat) (hj : j ≤ p) (h : p ≤ j + t) : m (j + t * (p + 1)) = 0 := by
  rw [closed p hp m C hs j t]
  by_cases e : j = p
  · subst e
    rw [hmp]
    grind
  · rw [rise_eq_zero p hp j t (by omega) h]
    grind

/-- `(pt + 1) ⋯ (pt + k) = k!` where `p = 0` -/
theorem rise_mul (p : Nat) (hp : (p : R) = 0) (t : Nat) : ∀ k, rise (p * t) k = (rise 0 k : R)
  | 0 => rfl
  | k + 1 => by
    rw [rise, rise, rise_mul p hp t k,
      show p * t + k + 1 = 0 + k + 1 + t * p by rw [Nat.mul_comm]; omega, cast_add_mul p hp _ t]

/-- `(j + t)! = j! (j + 1) ⋯ (j + t)` -/
theorem rise_split (j : Nat) : ∀ t, rise 0 (j + t) = (rise 0 j * rise j t : R)
  | 0 => by
    rw [Nat.add_zero, rise]
    grind
  | t + 1 => by
    rw [← Nat.add_assoc, rise, rise, rise_split j t, show 0 + (j + t) + 1 = j + t + 1 by omega]
    grind

/-- `k!` is a unit for `k < p` -/
theorem rise_unit (p : Nat) (hinv : ∀ i : Nat, 0 < i → i < p → ∃ u : R, (i : R) * u = 1) :
    ∀ k, k < p → ∃ v : R, rise 0 k * v = 1
  | 0, _ => ⟨1, by rw [rise]; grind⟩
  | k + 1, hk => by
    obtain ⟨v, hv⟩ := rise_unit p hinv k (by omega)
    obtain ⟨u, hu⟩ := hinv (0 + k + 1) (by omega) (by omega)
    exact ⟨v * u, by rw [rise]; grind⟩

/-- (170) where its bound is 0: `R(j + t(p + 1)) = Cᵗ R(j)` for `j + t < p` -/
theorem ratio (p : Nat) (hp : (p : R) = 0) (hinv : ∀ i : Nat, 0 < i → i < p → ∃ u : R, (i : R) * u = 1)
    (m r : Nat → R) (C : R) (hs : ∀ J, m (J + p + 1) = ((J + 1 : Nat) : R) * C * m J)
    (hr : ∀ j t, j ≤ p → r (j + t * (p + 1)) * rise (p * t) (j + t) = m (j + t * (p + 1)))
    (j t : Nat) (hjt : j + t < p) : r (j + t * (p + 1)) = C ^ t * r j := by
  have hJ := hr j t (by omega)
  have h0 := hr j 0 (by omega)
  rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h0
  rw [rise_mul p hp t, closed p hp m C hs j t, ← h0, rise_split j t] at hJ
  obtain ⟨v, hv⟩ := rise_unit p hinv (j + t) hjt
  rw [rise_split j t] at hv
  grind

/-- the hypotheses on the ring hold in `𝔽₅`, `p = 5` -/
theorem law166_consistent : ∃ R : Type, ∃ _ : Lean.Grind.CommRing R, (0 : R) ≠ 1 ∧ ((5 : Nat) : R) = 0 ∧
    ∀ i : Nat, 0 < i → i < 5 → ∃ u : R, (i : R) * u = 1 := by
  refine ⟨Fin 5, inferInstance, by decide, by decide, ?_⟩
  intro i h0 h5
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨4, by decide⟩

end ThetaLaws.Sqrt2.Law166
