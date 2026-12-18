import ThetaLaws.Congruent.Law910

/-!
# Law (7) at composite `n` and the sign of `Q_n`: the algebra

`proofs/congruent-hexagonal.md`, "## Law (7) at composite n" and "## The sign of Q_n". The elliptic-function steps
are cited: `Y(αu) = c_α ∏_t Y(u + t/α)` and the same for `X`, with `c_{αβ} = c_α c_β^{N(α)}`; the reduction mod `𝔓`;
Gauss's lemma. This file proves what follows from them by algebra.

* `law7_mul`: `Π_α/α = g^{N(α)-1} c_α/c'_α` with `g = -2κ'/λ`, so `Π_{αβ}/(αβ) = (Π_α/α)(Π_β/β)^{N(α)}`, and
  `law7_sign`: with signs at `α` and `β` and `N(α)` odd, the signs multiply.
* `odd_prod`: an odd function with period `n = 2m + 1` has `∏_{t=1}^{n-1} f(t) = (-1)^m (∏_{k=1}^m f(k))²`, which is
  `Π_{π_n} = (-1)^{(n-1)/2} Q_n²`.
* `sign_two`: `(π̄_q/π_p)₂ V_{pq} = s_q^{(p-1)/2}` for `V_{pq} = (-1)^{(p-1)(q-1)/4} (p/q) (s_q π_q/π_p)₂`.
-/

namespace ThetaLaws.Congruent

open Lean.Grind

section Field

variable {K : Type} [Field K]

theorem pow_mul_K (a : K) (n : Nat) : ∀ m : Nat, a ^ (n * m) = (a ^ n) ^ m
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | m + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul_K a n m, Semiring.pow_succ]

theorem mul_pow_K (a b : K) : ∀ m : Nat, (a * b) ^ m = a ^ m * b ^ m
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
  | m + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, mul_pow_K a b m]; grind

theorem pow_ne_zero_K {a : K} (h : a ≠ 0) : ∀ m : Nat, a ^ m ≠ 0
  | 0 => by rw [Semiring.pow_zero]; exact Field.zero_ne_one.symm
  | m + 1 => by
    rw [Semiring.pow_succ]; intro h0
    have := congrArg (· * a⁻¹) h0
    rw [Semiring.mul_assoc, Field.mul_inv_cancel h, Semiring.mul_one, Semiring.zero_mul] at this
    exact pow_ne_zero_K h m this

theorem mul_ne_zero_K {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h0
  have := congrArg (· * b⁻¹) h0
  rw [Semiring.mul_assoc, Field.mul_inv_cancel hb, Semiring.mul_one, Semiring.zero_mul] at this
  exact ha this

/-- **Law (7) at composite `n`.** `P_α = Π_α/α` satisfies `P_α c'_α = g^{N(α)-1} c_α`, from `α^{-3} = c_α ∏ Y(t/α)`,
`α^{-2} = c'_α ∏ X(t/α)` and `κ' f = (κ'/λ)(-2X/Y)`. With `c_{αβ} = c_α c_β^{N(α)}` and the same for `c'`,
`P_{αβ} = P_α P_β^{N(α)}`. -/
theorem law7_mul {g ca cb cab ca' cb' cab' Pa Pb Pab : K} {Na Nb : Nat} (hNa : 1 ≤ Na) (hNb : 1 ≤ Nb)
    (hca' : ca' ≠ 0) (hcb' : cb' ≠ 0) (hc : cab = ca * cb ^ Na) (hc' : cab' = ca' * cb' ^ Na)
    (ha : Pa * ca' = g ^ (Na - 1) * ca) (hb : Pb * cb' = g ^ (Nb - 1) * cb)
    (hab : Pab * cab' = g ^ (Na * Nb - 1) * cab) : Pab = Pa * Pb ^ Na := by
  have hexp : Na * Nb - 1 = (Na - 1) + (Nb - 1) * Na := by
    obtain ⟨a, rfl⟩ : ∃ a, Na = a + 1 := ⟨Na - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, Nb = b + 1 := ⟨Nb - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (a + 1) * (b + 1) = (a + b * (a + 1)) + 1 := by grind
    rw [this]; omega
  have hcab' : cab' ≠ 0 := by rw [hc']; exact mul_ne_zero_K hca' (pow_ne_zero_K hcb' Na)
  have hpb := congrArg (· ^ Na) hb
  rw [mul_pow_K, mul_pow_K] at hpb
  have key : Pab * cab' = (Pa * Pb ^ Na) * cab' := by
    rw [hab, hexp, Semiring.pow_add, pow_mul_K, hc, hc']
    have e1 : Pa * Pb ^ Na * (ca' * cb' ^ Na) = (Pa * ca') * (Pb ^ Na * cb' ^ Na) := by grind
    rw [e1, ha, hpb]; grind
  have := congrArg (· * cab'⁻¹) key
  rwa [Semiring.mul_assoc, Semiring.mul_assoc, Field.mul_inv_cancel hcab', Semiring.mul_one,
    Semiring.mul_one] at this

/-- **Law (7) at composite `n`, the signs.** If `P_α = s_α`, `P_β = s_β`, `s_β² = 1` and `N(α)` is odd, then
`P_{αβ} = s_α s_β`: the sign `(√-3/π)₂` of (7) multiplies over the primes of `n`. -/
theorem law7_sign {Pa Pb Pab sa sb : K} {Na : Nat} (hodd : Na % 2 = 1) (hsb : sb * sb = 1)
    (hmul : Pab = Pa * Pb ^ Na) (ha : Pa = sa) (hb : Pb = sb) : Pab = sa * sb := by
  have hp : ∀ k : Nat, sb ^ (2 * k + 1) = sb := by
    intro k; induction k with
    | zero => rw [Semiring.pow_succ, Semiring.pow_zero]; grind
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, ih]; grind
  rw [hmul, ha, hb, show Na = 2 * (Na / 2) + 1 by omega, hp]

end Field

section Ring

variable {R : Type} [CommRing R]

/-- `∏_{t=a}^{a+len-1} f(t)` -/
def prodIco (f : Int → R) (a : Int) : Nat → R
  | 0 => 1
  | len + 1 => prodIco f a len * f (a + len)

theorem prodIco_append (f : Int → R) (a : Int) (m : Nat) :
    ∀ k : Nat, prodIco f a (m + k) = prodIco f a m * prodIco f (a + m) k
  | 0 => by simp only [Nat.add_zero, prodIco]; grind
  | k + 1 => by
    rw [← Nat.add_assoc, prodIco, prodIco_append f a m k, prodIco,
      show a + ((m + k : Nat) : Int) = a + (m : Int) + (k : Int) by omega]
    grind

theorem prodIco_shift (f : Int → R) (a : Int) (c : Int) :
    ∀ len : Nat, prodIco f (a + c) len = prodIco (fun t => f (t + c)) a len
  | 0 => rfl
  | len + 1 => by
    rw [prodIco, prodIco, prodIco_shift f a c len, show a + c + (len : Int) = a + len + c by omega]

theorem prodIco_front (f : Int → R) (a : Int) :
    ∀ len : Nat, prodIco f a (len + 1) = f a * prodIco f (a + 1) len
  | 0 => by simp only [prodIco, Int.natCast_zero, Int.add_zero]; grind
  | len + 1 => by
    rw [prodIco, prodIco_front f a len, prodIco, show a + ((len + 1 : Nat) : Int) = a + 1 + (len : Int) by omega]
    grind

/-- the product of `f` over `[a, a + len)` read backwards -/
theorem prodIco_reverse (f : Int → R) :
    ∀ (len : Nat) (a : Int), prodIco f a len = prodIco (fun t => f (2 * a + len - 1 - t)) a len
  | 0, _ => rfl
  | len + 1, a => by
    rw [prodIco, prodIco_reverse f len a, prodIco_front, prodIco_shift]
    have e1 : (fun t => f (2 * a + ((len + 1 : Nat) : Int) - 1 - (t + 1))) =
        (fun t => f (2 * a + (len : Int) - 1 - t)) := by
      funext t; congr 1; omega
    have e2 : f (2 * a + ((len + 1 : Nat) : Int) - 1 - a) = f (a + len) := by congr 1; omega
    rw [e1, e2]; grind

theorem prodIco_mul (f g : Int → R) (a : Int) :
    ∀ len : Nat, prodIco (fun t => f t * g t) a len = prodIco f a len * prodIco g a len
  | 0 => by simp only [prodIco]; grind
  | len + 1 => by rw [prodIco, prodIco, prodIco, prodIco_mul f g a len]; grind

theorem prodIco_const (c : R) (a : Int) : ∀ len : Nat, prodIco (fun _ => c) a len = c ^ len
  | 0 => by rw [Semiring.pow_zero]; rfl
  | len + 1 => by rw [prodIco, prodIco_const c a len, Semiring.pow_succ]

/-- **`Π_{π_n} = (-1)^{(n-1)/2} Q_n²`.** An odd `f` of period `n = 2m + 1` pairs `t` with `n - t`:
`∏_{t=1}^{2m} f(t) = (-1)^m (∏_{k=1}^m f(k))²`. Here `f(t) = κ' f(t/π_n)`, as `t ↦ t/π_n` runs over the nonzero
residues mod `π_n`. -/
theorem odd_prod (f : Int → R) (m : Nat) (hper : ∀ t, f (t + (2 * m + 1 : Nat)) = f t) (hodd : ∀ t, f (-t) = -f t) :
    prodIco f 1 (2 * m) = (-1) ^ m * (prodIco f 1 m * prodIco f 1 m) := by
  rw [show 2 * m = m + m by omega, prodIco_append, prodIco_shift, prodIco_reverse (fun t => f (t + m)) m 1]
  have e1 : (fun t => f (2 * 1 + (m : Int) - 1 - t + m)) = (fun t => (-1 : R) * f t) := by
    funext t
    have := hper (-t); rw [hodd] at this
    rw [show 2 * 1 + (m : Int) - 1 - t + m = -t + ((2 * m + 1 : Nat) : Int) by omega, this]; grind
  rw [e1, prodIco_mul, prodIco_const]
  grind

end Ring

open GW

/-- **The sign of `Q_n`, two primes.** With `V_{pq} = (-1)^{(p-1)(q-1)/4} (p/q) (s_q π_q/π_p)₂`:
`(π̄_q/π_p)₂ V_{pq} = (s_q/p) = s_q^{(p-1)/2}`, as `π̄_q π_q = q` and `(p/q)(q/p) = (-1)^{(p-1)(q-1)/4}`. `χ` is
`(·/π_p)₂`: multiplicative, and `(a/p)` on rational `a`. -/
theorem sign_two (S : Jacobi) (χ : GW → Int) {p q : Nat} {πq : GW} {s : Int}
    (hmul : ∀ α β, χ (α * β) = χ α * χ β) (hrat : ∀ a : Int, χ (ofInt a) = S.J a p)
    (hp : p % 2 = 1) (hq : q % 2 = 1) (hpq : Nat.Coprime p q) (hπ : πq.norm = q) (hs : s = 1 ∨ s = -1) :
    χ (conj πq) * ((if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * S.J p q * χ (ofInt s * πq)) =
      if s = 1 ∨ p % 4 = 1 then 1 else -1 := by
  have h1 : χ (conj πq) * χ (ofInt s * πq) = S.J s p * S.J q p := by
    rw [← hmul, show conj πq * (ofInt s * πq) = ofInt s * (conj πq * πq) by
      apply ext' <;> simp only [conj, ofInt, mul_a, mul_b] <;> grind, hmul, conj_mul_self, hπ, hrat, hrat]
  have hr := S.recip p q hp hq hpq
  have hs' : S.J s p = if s = 1 ∨ p % 4 = 1 then 1 else -1 := by
    rcases hs with h | h <;> subst h
    · rw [S.one hp]; simp
    · rw [S.neg_one _ hp]; by_cases h4 : p % 4 = 1 <;> simp [h4]
  generalize χ (conj πq) = A at h1 ⊢
  generalize χ (ofInt s * πq) = B at h1 ⊢
  have e : A * ((if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * S.J p q * B) =
      (if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * (S.J p q * S.J q p) * S.J s p := by
    calc _ = (if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * S.J p q * (A * B) := by grind
      _ = _ := by rw [h1]; grind
  rw [e, hr, hs']
  by_cases h3 : p % 4 = 3 ∧ q % 4 = 3
  · simp only [eq_true h3, ↓reduceIte]
    by_cases hD : s = 1 ∨ p % 4 = 1
    · simp only [eq_true hD, ↓reduceIte]; decide
    · simp only [eq_false hD, ↓reduceIte]; decide
  · simp only [eq_false h3, ↓reduceIte]
    by_cases hD : s = 1 ∨ p % 4 = 1
    · simp only [eq_true hD, ↓reduceIte]; decide
    · simp only [eq_false hD, ↓reduceIte]; decide

end ThetaLaws.Congruent
