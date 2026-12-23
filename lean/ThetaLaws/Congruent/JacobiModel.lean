import ThetaLaws.Congruent.Reciprocity

/-!
# A model of the Jacobi symbol

`jac a n` is the product of the Legendre symbols `(a/p)` over the prime factors `p` of `n` with multiplicity,
taken by dividing out the least prime factor `minFac n` at each step. Every field of
`ThetaLaws.Congruent.Jacobi` is proved from the Legendre symbol of `ThetaLaws.Congruent.Legendre` and
quadratic reciprocity of `ThetaLaws.Congruent.Reciprocity`, so `Jacobi.model : Jacobi` is a real symbol and
every theorem that takes `(S : Jacobi)` holds for it.

* `jac_prime_mul`: `(a/pk) = (a/p)(a/k)` for a prime `p` and any `k ≥ 1`, whichever prime factor is divided out
  first. Every field is then an induction on the prime factors of an odd `n` (`odd_ind`).
* `jac_recip`: reciprocity for odd coprime `m` and `n`, first for `n` prime by induction on `m`, then for
  `n` by induction on its factors.
* `jac_examples`: the values of `jacobi.py` that `decide` checks, such as `(2/15) = 1`, `(7/15) = -1`
  and `(-1/21) = 1`.

The symbol is computed with structural recursion on a fuel of `n` steps, so `decide` evaluates it. See the
section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences

/-- the least divisor `≥ d` of `n`, found by trial division with a fuel -/
def mfAux (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | f + 1, d => if n % d = 0 then d else mfAux n f (d + 1)

/-- the least prime factor of `n ≥ 2` -/
def minFac (n : Nat) : Nat := mfAux n n 2

theorem mfAux_spec (n : Nat) : ∀ f d, 2 ≤ d → d ≤ n → n < d + f →
    mfAux n f d ∣ n ∧ d ≤ mfAux n f d ∧ ∀ e, d ≤ e → e ∣ n → mfAux n f d ≤ e
  | 0, d, _, h1, h2 => by omega
  | f + 1, d, hd, h1, h2 => by
    simp only [mfAux]
    by_cases h : n % d = 0
    · simp only [h, ↓reduceIte]
      exact ⟨Nat.dvd_of_mod_eq_zero h, Nat.le_refl _, fun e he _ => he⟩
    · simp only [h, ↓reduceIte]
      have hlt : d < n := by
        rcases Nat.lt_or_eq_of_le h1 with h3 | h3
        · exact h3
        · exact absurd (by rw [← h3]; exact Nat.mod_self d) h
      obtain ⟨a, b, c⟩ := mfAux_spec n f (d + 1) (by omega) (by omega) (by omega)
      refine ⟨a, by omega, fun e he hdn => ?_⟩
      apply c e _ hdn
      rcases Nat.lt_or_eq_of_le he with h3 | h3
      · omega
      · subst h3; exact absurd (Nat.mod_eq_zero_of_dvd hdn) h

theorem minFac_spec {n : Nat} (hn : 2 ≤ n) :
    minFac n ∣ n ∧ 2 ≤ minFac n ∧ ∀ e, 2 ≤ e → e ∣ n → minFac n ≤ e :=
  mfAux_spec n n 2 (Nat.le_refl _) hn (by omega)

theorem minFac_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (minFac n) := by
  obtain ⟨h1, h2, h3⟩ := minFac_spec hn
  refine ⟨h2, fun m hm => ?_⟩
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  · right
    have hm0 : m ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hm
      omega
    have := h3 m (by omega) (Nat.dvd_trans hm h1)
    have := Nat.le_of_dvd (by omega) hm
    omega

/-- the symbol with a fuel -/
def jacF : Nat → Int → Nat → Int
  | 0, _, _ => 1
  | f + 1, a, n => if n ≤ 1 then 1 else leg a (minFac n) * jacF f a (n / minFac n)

/-- **the Jacobi symbol** `(a/n)`: the product of `(a/p)` over the prime factors of `n` -/
def jac (a : Int) (n : Nat) : Int := jacF n a n

theorem jacF_stable (a : Int) : ∀ f g n, n ≤ f → n ≤ g → jacF f a n = jacF g a n
  | 0, g, n, h1, h2 => by
    cases g with
    | zero => rfl
    | succ g => simp only [jacF]; simp only [show n ≤ 1 by omega, ↓reduceIte]
  | f + 1, g, n, h1, h2 => by
    cases g with
    | zero => have : n = 0 := by omega
              subst this; simp [jacF]
    | succ g =>
      simp only [jacF]
      by_cases hn : n ≤ 1
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hm := minFac_spec (n := n) (by omega)
        have hlt : n / minFac n < n := Nat.div_lt_self (by omega) (by omega)
        rw [jacF_stable a f g (n / minFac n) (by omega) (by omega)]

theorem jac_one (a : Int) : jac a 1 = 1 := by simp [jac, jacF]

theorem jac_unfold (a : Int) {n : Nat} (hn : 2 ≤ n) :
    jac a n = leg a (minFac n) * jac a (n / minFac n) := by
  have hm := minFac_spec hn
  have hlt : n / minFac n < n := Nat.div_lt_self (by omega) (by omega)
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  simp only [jac, jacF]
  simp only [show ¬ f + 1 ≤ 1 by omega, ↓reduceIte]
  congr 1
  exact jacF_stable a f _ _ (by omega) (by omega)

theorem minFac_prime_eq {p : Nat} (hp : IsPrime p) : minFac p = p := by
  obtain ⟨h1, h2, h3⟩ := minFac_spec hp.two_le
  rcases hp.2 _ h1 with h | h
  · omega
  · exact h

theorem jac_prime {p : Nat} (hp : IsPrime p) (a : Int) : jac a p = leg a p := by
  rw [jac_unfold a hp.two_le, minFac_prime_eq hp, Nat.div_self (by have := hp.two_le; omega), jac_one,
    Int.mul_one]

/-- `(a/pk) = (a/p)(a/k)` for a prime `p`, whichever prime factor is divided out first -/
theorem jac_prime_mul {p : Nat} (hp : IsPrime p) (a : Int) : ∀ k, 1 ≤ k → jac a (p * k) = leg a p * jac a k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    have hp2 := hp.two_le
    by_cases k1 : k = 1
    · subst k1; rw [Nat.mul_one, jac_prime hp, jac_one, Int.mul_one]
    · have hk2 : 2 ≤ k := by omega
      have hn2 : 2 ≤ p * k := Nat.le_trans (by omega) (Nat.mul_le_mul hp2 hk2)
      obtain ⟨h1, h2, h3⟩ := minFac_spec hn2
      have hmp := minFac_prime hn2
      rw [jac_unfold a hn2]
      generalize minFac (p * k) = m at h1 h2 h3 hmp ⊢
      by_cases hmd : m ∣ p
      · have : m = p := (hp.2 m hmd).resolve_left (by omega)
        rw [this, Nat.mul_div_cancel_left k (by omega)]
      · obtain ⟨k', hk'⟩ := hmp.dvd_mul h1 |>.resolve_left hmd
        have hk'pos : 1 ≤ k' := by
          rcases Nat.eq_zero_or_pos k' with h | h
          · subst h; omega
          · exact h
        have hlt : k' < k := by
          have : m * k' ≥ 2 * k' := Nat.mul_le_mul_right _ h2
          omega
        have hpk : p * k = m * (p * k') := by
          rw [hk', Nat.mul_left_comm]
        rw [hpk, Nat.mul_div_cancel_left _ (by omega), ih k' hlt hk'pos]
        have hmk : minFac k = m := by
          obtain ⟨a1, a2, a3⟩ := minFac_spec hk2
          have : m ≤ minFac k := h3 _ a2 (Nat.dvd_trans a1 (Nat.dvd_mul_left k p))
          have : minFac k ≤ m := a3 m h2 ⟨k', hk'⟩
          omega
        rw [jac_unfold a hk2, hmk, hk', Nat.mul_div_cancel_left _ (by omega)]
        grind

theorem odd_of_mul {m k : Nat} (h : (m * k) % 2 = 1) : m % 2 = 1 ∧ k % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2] at h <;> simp [h1, h2]

/-- induction on the prime factors of an odd number -/
theorem odd_ind (P : Nat → Prop) (h1 : P 1)
    (hs : ∀ p k, IsPrime p → p % 2 = 1 → k % 2 = 1 → P k → P (p * k)) : ∀ n, n % 2 = 1 → P n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases n1 : n = 1
    · subst n1; exact h1
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨hd, h2, h3⟩ := minFac_spec hn2
      have hmp := minFac_prime hn2
      obtain ⟨k, hk⟩ := hd
      have hmk : minFac n % 2 = 1 ∧ k % 2 = 1 := odd_of_mul (by rw [← hk]; exact hn)
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; omega
        · exact h
      have hkn : k < n := by
        have : minFac n * k ≥ 2 * k := Nat.mul_le_mul_right _ h2
        omega
      have := hs _ k hmp hmk.1 hmk.2 (ih k hkn hmk.2)
      rw [← hk] at this
      exact this

theorem odd_pos {n : Nat} (h : n % 2 = 1) : 1 ≤ n := by omega

/-! ## The fields of `Jacobi` -/

theorem jac_mul_left {n : Nat} (hn : n % 2 = 1) (a b : Int) : jac (a * b) n = jac a n * jac b n := by
  revert a b
  refine odd_ind (fun n => ∀ a b : Int, jac (a * b) n = jac a n * jac b n) ?_ ?_ n hn
  · intro a b; simp [jac_one]
  · intro p k hp hpo hko ih a b
    rw [jac_prime_mul hp _ k (odd_pos hko), jac_prime_mul hp _ k (odd_pos hko),
      jac_prime_mul hp _ k (odd_pos hko), leg_mul hp hpo, ih]
    grind

theorem jac_mul_right (a : Int) {m n : Nat} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    jac a (m * n) = jac a m * jac a n := by
  refine odd_ind (fun m => jac a (m * n) = jac a m * jac a n) ?_ ?_ m hm
  · simp [jac_one]
  · intro p k hp hpo hko ih
    have hkn : 1 ≤ k * n := by
      have := odd_pos hko; have := odd_pos hn; exact Nat.le_trans (by omega) (Nat.mul_le_mul ‹1 ≤ k› ‹1 ≤ n›)
    rw [Nat.mul_assoc, jac_prime_mul hp a _ hkn, jac_prime_mul hp a k (odd_pos hko), ih]
    grind

theorem jac_period {n : Nat} (hn : n % 2 = 1) (a k : Int) : jac (a + k * n) n = jac a n := by
  revert a k
  refine odd_ind (fun n => ∀ a k : Int, jac (a + k * n) n = jac a n) ?_ ?_ n hn
  · intro a k; simp [jac_one]
  · intro p m hp hpo hmo ih a k
    rw [jac_prime_mul hp _ m (odd_pos hmo), jac_prime_mul hp _ m (odd_pos hmo)]
    have e1 : a + k * ((p * m : Nat) : Int) = a + (k * m) * p := by push_cast; grind
    have e2 : a + k * ((p * m : Nat) : Int) = a + (k * p) * m := by push_cast; grind
    have A : leg (a + k * ((p * m : Nat) : Int)) p = leg a p := by rw [e1]; exact leg_period hp hpo a (k * m)
    have B : jac (a + k * ((p * m : Nat) : Int)) m = jac a m := by rw [e2]; exact ih a (k * p)
    rw [A, B]

theorem jac_neg_one {n : Nat} (hn : n % 2 = 1) : jac (-1) n = if n % 4 = 1 then 1 else -1 := by
  refine odd_ind (fun n => jac (-1) n = if n % 4 = 1 then 1 else -1) ?_ ?_ n hn
  · simp [jac_one]
  · intro p k hp hpo hko ih
    rw [jac_prime_mul hp _ k (odd_pos hko), ih, leg_neg_one hp hpo]
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;>
      rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with h' | h' <;>
      simp [Nat.mul_mod, h, h']

theorem jac_two {n : Nat} (hn : n % 2 = 1) : jac 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  refine odd_ind (fun n => jac 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1) ?_ ?_ n hn
  · simp [jac_one]
  · intro p k hp hpo hko ih
    rw [jac_prime_mul hp _ k (odd_pos hko), ih, leg_two hp hpo]
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h <;>
      rcases (by omega : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7) with h' | h' | h' | h' <;>
      simp [Nat.mul_mod, h, h']

theorem jac_sign {n : Nat} (hn : n % 2 = 1) (a : Int) (h : Nat.Coprime a.natAbs n) :
    jac a n = 1 ∨ jac a n = -1 := by
  revert h
  refine odd_ind (fun n => Nat.Coprime a.natAbs n → jac a n = 1 ∨ jac a n = -1) ?_ ?_ n hn
  · intro _; simp [jac_one]
  · intro p k hp hpo hko ih hc
    obtain ⟨hc1, hc2⟩ := Nat.coprime_mul_iff_right.1 hc
    rw [jac_prime_mul hp _ k (odd_pos hko)]
    have hnd : ¬ (p : Int) ∣ a := by
      intro hd
      have h1 : p ∣ a.natAbs := Int.ofNat_dvd_left.1 hd
      have h2 : p ∣ Nat.gcd a.natAbs p := Nat.dvd_gcd h1 (Nat.dvd_refl p)
      rw [hc1.gcd_eq_one] at h2
      have := Nat.le_of_dvd (by omega) h2
      have := hp.two_le
      omega
    rcases leg_sq_cases hnd with h1 | h1 <;> rcases ih hc2 with h2 | h2 <;> rw [h1, h2] <;> simp

/-- `-1` if both are `3 (mod 4)`, else `1` -/
def eps (m n : Nat) : Int := if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1

theorem eps_mul_right {m n₁ n₂ : Nat} (hm : m % 2 = 1) (h₁ : n₁ % 2 = 1) (h₂ : n₂ % 2 = 1) :
    eps m (n₁ * n₂) = eps m n₁ * eps m n₂ := by
  unfold eps
  rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with h | h <;>
    rcases (by omega : n₁ % 4 = 1 ∨ n₁ % 4 = 3) with h' | h' <;>
    rcases (by omega : n₂ % 4 = 1 ∨ n₂ % 4 = 3) with h'' | h'' <;>
    simp [Nat.mul_mod, h, h', h'']

theorem eps_mul_left {m₁ m₂ n : Nat} (h₁ : m₁ % 2 = 1) (h₂ : m₂ % 2 = 1) (hn : n % 2 = 1) :
    eps (m₁ * m₂) n = eps m₁ n * eps m₂ n := by
  unfold eps
  rcases (by omega : m₁ % 4 = 1 ∨ m₁ % 4 = 3) with h | h <;>
    rcases (by omega : m₂ % 4 = 1 ∨ m₂ % 4 = 3) with h' | h' <;>
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h'' | h'' <;>
    simp [Nat.mul_mod, h, h', h'']

theorem eps_one_left (n : Nat) : eps 1 n = 1 := by simp [eps]

theorem jac_one_left {n : Nat} (hn : n % 2 = 1) : jac 1 n = 1 := by
  refine odd_ind (fun n => jac 1 n = 1) ?_ ?_ n hn
  · exact jac_one 1
  · intro p k hp hpo hko ih
    rw [jac_prime_mul hp _ k (odd_pos hko), ih, leg_one hp hpo]; rfl

theorem coprime_ne_of_prime {p q : Nat} (hp : IsPrime p) (h : Nat.Coprime q p) : q ≠ p := by
  rintro rfl
  have := Nat.coprime_self q |>.1 h
  have := hp.two_le
  omega

/-- reciprocity for a prime `p` and odd `m` -/
theorem jac_recip_prime {p : Nat} (hp : IsPrime p) (hpo : p % 2 = 1) {m : Nat} (hm : m % 2 = 1)
    (hc : Nat.Coprime m p) : jac (m : Int) p * jac (p : Int) m = eps m p := by
  revert hc
  refine odd_ind (fun m => Nat.Coprime m p → jac (m : Int) p * jac (p : Int) m = eps m p) ?_ ?_ m hm
  · intro _; simp [jac_one, jac_one_left hpo, eps_one_left]
  · intro q k hq hqo hko ih hc
    obtain ⟨hc1, hc2⟩ := Nat.coprime_mul_iff_left.1 hc
    have hqp := coprime_ne_of_prime hp hc1
    have hr := leg_recip hq hp hqo hpo hqp
    rw [Int.natCast_mul, jac_mul_left hpo, jac_prime hp, jac_prime_mul hq _ k (odd_pos hko),
      eps_mul_left hqo hko hpo, ← ih hc2]
    have : eps q p = leg (p : Int) q * leg (q : Int) p := by unfold eps; exact hr.symm
    rw [this]
    grind

/-- **Reciprocity for the Jacobi symbol**: `(m/n)(n/m) = (-1)^{(m-1)(n-1)/4}` for odd coprime `m`, `n` -/
theorem jac_recip {m n : Nat} (hm : m % 2 = 1) (hn : n % 2 = 1) (hc : Nat.Coprime m n) :
    jac (m : Int) n * jac (n : Int) m = if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1 := by
  show _ = eps m n
  revert hc
  refine odd_ind (fun n => Nat.Coprime m n → jac (m : Int) n * jac (n : Int) m = eps m n) ?_ ?_ n hn
  · intro _
    have : eps m 1 = 1 := by simp [eps]
    have e : ((1 : Nat) : Int) = 1 := rfl
    rw [this, jac_one, e, jac_one_left hm, Int.mul_one]
  · intro p k hp hpo hko ih hc
    obtain ⟨hc1, hc2⟩ := Nat.coprime_mul_iff_right.1 hc
    have h1 := jac_recip_prime hp hpo hm hc1
    have h2 := ih hc2
    rw [Int.natCast_mul, jac_mul_left hm, jac_prime_mul hp _ k (odd_pos hko),
      eps_mul_right hm hpo hko, ← h1, ← h2, ← jac_prime hp]
    grind

/-- **A model of the Jacobi symbol**: every theorem that takes `(S : Jacobi)` holds for it -/
def Jacobi.model : Jacobi where
  J := jac
  mul a b _ hn := jac_mul_left hn a b
  mul_mod a _ _ hm hn := jac_mul_right a hm hn
  period a k _ hn := jac_period hn a k
  neg_one _ hn := jac_neg_one hn
  two _ hn := jac_two hn
  recip _ _ hm hn hc := jac_recip hm hn hc
  sign a _ hn hc := jac_sign hn a hc

theorem Jacobi.model_J : Jacobi.model.J = jac := rfl

/-- **Euler's criterion for the Jacobi symbol at a prime**: `(a/p) ≡ a^((p-1)/2) (mod p)` -/
theorem jac_euler {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a : Int) :
    (p : Int) ∣ a ^ ((p - 1) / 2) - jac a p := by
  rw [jac_prime hp]; exact leg_euler hp hodd a

/-- the values of `jacobi.py` at a handful of arguments, with a zero where `gcd(a, n) > 1` -/
theorem jac_examples :
    jac 2 15 = 1 ∧ jac 7 15 = -1 ∧ jac (-1) 21 = 1 ∧ jac 3 35 = 1 ∧ jac 5 21 = 1 ∧ jac 10 21 = -1 ∧
    jac (-3) 45 = 0 ∧ jac 6 35 = -1 ∧ jac 0 9 = 0 ∧ jac 9 27 = 0 ∧ jac 2 105 = 1 ∧ jac (-5) 77 = -1 ∧
    jac 11 1 = 1 := by
  decide

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.mfAux_spec
#print axioms ThetaLaws.Congruent.minFac_spec
#print axioms ThetaLaws.Congruent.minFac_prime
#print axioms ThetaLaws.Congruent.jacF_stable
#print axioms ThetaLaws.Congruent.jac_one
#print axioms ThetaLaws.Congruent.jac_unfold
#print axioms ThetaLaws.Congruent.minFac_prime_eq
#print axioms ThetaLaws.Congruent.jac_prime
#print axioms ThetaLaws.Congruent.jac_prime_mul
#print axioms ThetaLaws.Congruent.odd_of_mul
#print axioms ThetaLaws.Congruent.odd_ind
#print axioms ThetaLaws.Congruent.odd_pos
#print axioms ThetaLaws.Congruent.jac_mul_left
#print axioms ThetaLaws.Congruent.jac_mul_right
#print axioms ThetaLaws.Congruent.jac_period
#print axioms ThetaLaws.Congruent.jac_neg_one
#print axioms ThetaLaws.Congruent.jac_two
#print axioms ThetaLaws.Congruent.jac_sign
#print axioms ThetaLaws.Congruent.eps_mul_right
#print axioms ThetaLaws.Congruent.eps_mul_left
#print axioms ThetaLaws.Congruent.eps_one_left
#print axioms ThetaLaws.Congruent.jac_one_left
#print axioms ThetaLaws.Congruent.coprime_ne_of_prime
#print axioms ThetaLaws.Congruent.jac_recip_prime
#print axioms ThetaLaws.Congruent.jac_recip
#print axioms ThetaLaws.Congruent.Jacobi.model
#print axioms ThetaLaws.Congruent.Jacobi.model_J
#print axioms ThetaLaws.Congruent.jac_euler
#print axioms ThetaLaws.Congruent.jac_examples
