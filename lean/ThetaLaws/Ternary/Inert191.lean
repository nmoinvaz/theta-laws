/-!
# Law (191): the finite and algebraic steps of `proofs/inert-191.md`

Core Lean only. `d` is a prime, `L.f a` the symbol `(a/d)` (`Leg`), `M_d` the set `Mset` of `m ≡ 3 (mod 4)` with
`d ∤ m` and `(-m/d) = 1`. Coefficients are functions `ℕ → ℚ`, with `m` the index, so `b m` is the coefficient at `q^m`
and `0` is allowed anywhere. The deep inputs are fields of `Hyp`, in the page's words:

* `thmC`, `coef`: Theorem C of Gross–Kohnen–Zagier at `E`, (1.1) `n(m) = c(-m) t_f`, and (2.1) `b(m) = 2 c(-m)`;
* `hV_b`, `rec_b`, `hV_g`, `rec_g`: Propositions 1 and 2, `H ∈ V_d` and `T(ℓ²) H = a_ℓ H`, and the same for `g₊`
  (`inert-190.md`), with `T(ℓ²)` acting by `b(m) ↦ b(ℓ²m) + ε(ℓ, m) b(m) + ℓ b(m/ℓ²)` (`Rec`), where `ε(ℓ, m)` stands
  for `(-m/ℓ)` and is any function: no step uses a property of it;
* `hV_add`: `V_d` is closed under `h ↦ h + t g₊` (here `t = 1`, the one value the step needs);
* `waldspurger`: Corollaire 2, `h(m)² Λ(m') = h(m')² Λ(m)` for `h ∈ V_d` and fundamental `m`, `m'` of `M_d` in one class
  mod 8, with `Λ(m) = L(f, χ_{-m}, 1) √m`;
* `law190`, `κ_ne`: (190) on a class, `Λ(m) = κ_C g₊(m)²` with `κ_C ≠ 0`.

Proved:

* `rec_unique`: two sequences that obey `Rec` with the same `a`, `ε` and agree at the fundamental `m` of a set `P ⊆ M_d`
  closed under `m ↦ m/ℓ²` agree on all of `P` (Proposition 2 fixes `m = m₀ f₀²` from its fundamental divisors).
* `Hyp.fund_coeff`: on a class, `H(m) = a_C g₊(m)` at the fundamental `m`, with `a_C = H(m')/g₊(m')`; it applies the
  relation of Waldspurger to `H` and to `H + g₊`. `mixed_sign` is the page's form: `H(m) = ±a g₊(m)` with both signs on
  one class gives `a = 0`.
* `Hyp.law191_class`: `n(m) = s_C g₊(m)` at every `m ∈ M_d` of the class of `m₀`, with `s_C = n(m₀)/g₊(m₀)`.
* `Hyp.law191_W1`, `Hyp.s_eq_of_W1`: with (W1), `s_3 = s_7`.
* `model`: every hypothesis holds at `d = 11`, with `g₊ = 1` on `M_d`, `a = 1`, `ε(ℓ, m) = -ℓ [ℓ² ∣ m]`, `s = -2`
  and the table values `m₀ = 35, 7`; `no_link`: another model has `a_3 ≠ a_7`, so nothing but (W1) links them.
* `mutant_*`: each of the three steps fails when its hypothesis is dropped.

Not proved: Theorem C, the Jacobi form, Propositions 1 and 2, Waldspurger's corollary, (190), (W1), and that a model
exists with `ε` the Legendre symbol.
-/

namespace ThetaLaws.Ternary.Inert191

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hk : ∃ k, k ∣ n ∧ k ≠ 1 ∧ k ≠ n := by
        refine Classical.byContradiction fun hc => ?_
        apply hp
        refine ⟨hn, fun k hk => ?_⟩
        by_cases h1 : k = 1
        · exact Or.inl h1
        · by_cases h2 : k = n
          · exact Or.inr h2
          · exact absurd ⟨k, hk, h1, h2⟩ hc
      obtain ⟨k, hkn, h1, h2⟩ := hk
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; have := Nat.eq_zero_of_zero_dvd hkn; omega
      have hkle : k ≤ n := Nat.le_of_dvd (by omega) hkn
      obtain ⟨p, hpp, hpk⟩ := ih k (by omega) (by omega)
      exact ⟨p, hpp, Nat.dvd_trans hpk hkn⟩

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hc : Nat.Coprime p a := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) ha
    exact hc.dvd_of_dvd_mul_left h

theorem sq_mod8 {l : Nat} (h : l % 2 = 1) : l * l % 8 = 1 := by
  have : l % 8 = 1 ∨ l % 8 = 3 ∨ l % 8 = 5 ∨ l % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [Nat.mul_mod, h]

/-- the symbol `(a/d)`: multiplicative on integers prime to `d`, with values `±1` there -/
structure Leg (d : Nat) where
  f : Int → Int
  mul : ∀ a b : Int, a % d ≠ 0 → b % d ≠ 0 → f (a * b) = f a * f b
  unit : ∀ a : Int, a % d ≠ 0 → f a = 1 ∨ f a = -1

/-- `M_d`: `m ≡ 3 (mod 4)`, `d ∤ m` and `(-m/d) = 1` -/
def Mset (d : Nat) (L : Leg d) (m : Nat) : Prop := m % 4 = 3 ∧ m % d ≠ 0 ∧ L.f (-(m : Int)) = 1

/-- `m` is squarefree, so `-m` is a fundamental discriminant at `m ≡ 3 (mod 4)` -/
def Fund (m : Nat) : Prop := ∀ k, 2 ≤ k → ¬ k * k ∣ m

theorem nat_mod_ne {m d : Nat} (h : m % d ≠ 0) : (m : Int) % (d : Int) ≠ 0 := by
  intro h'
  apply h
  have : (d : Int) ∣ (m : Int) := Int.dvd_of_emod_eq_zero h'
  exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp this)

theorem neg_mod_ne {x : Int} {d : Nat} (h : x % (d : Int) ≠ 0) : (-x) % (d : Int) ≠ 0 := by
  intro h'
  apply h
  have : (d : Int) ∣ -x := Int.dvd_of_emod_eq_zero h'
  exact Int.emod_eq_zero_of_dvd ((Int.dvd_neg).1 this)

theorem not_dvd_of {d a b : Nat} (h : (a * b) % d ≠ 0) : a % d ≠ 0 ∧ b % d ≠ 0 := by
  constructor
  · intro h0; exact h (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_right a b)))
  · intro h0; exact h (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left b a)))

/-- the symbol at `ℓ²m` is that at `m` when `ℓ²` and `m` are prime to `d` -/
theorem sym_sq {d : Nat} (L : Leg d) {l m : Nat} (hll : (l * l) % d ≠ 0) (hm : m % d ≠ 0) :
    L.f (-((l * l * m : Nat) : Int)) = L.f (-(m : Int)) := by
  have e : -((l * l * m : Nat) : Int) = ((l : Int) * l) * (-(m : Int)) := by push_cast; grind
  have hl := (not_dvd_of (d := d) (a := l) (b := l) hll).1
  have hl' := nat_mod_ne hl
  have hll' : ((l : Int) * l) % (d : Int) ≠ 0 := by exact_mod_cast nat_mod_ne hll
  rw [e, L.mul _ _ hll' (neg_mod_ne (nat_mod_ne hm))]
  have hu := L.unit (l : Int) hl'
  have : L.f ((l : Int) * l) = 1 := by
    rw [L.mul _ _ hl' hl']; rcases hu with h | h <;> rw [h] <;> decide
  rw [this, Int.one_mul]

variable {d : Nat} {L : Leg d}

/-- a prime `ℓ` with `ℓ² ∣ m` at `m ∈ M_d` is odd and prime to `2d`, and `m/ℓ² ∈ M_d` -/
theorem Mset_div (hd : IsPrime d) {m l : Nat} (hm : Mset d L m) (hl : IsPrime l) (hll : l * l ∣ m) :
    Mset d L (m / (l * l)) ∧ l % 2 = 1 ∧ ¬ l ∣ 2 * d := by
  obtain ⟨m1, hm1⟩ := hll
  have hl0 : 0 < l * l := Nat.mul_pos (by have := hl.1; omega) (by have := hl.1; omega)
  have hdiv : m / (l * l) = m1 := by rw [hm1]; exact Nat.mul_div_cancel_left m1 hl0
  have hodd : l % 2 = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have h2 : 2 ∣ l := by omega
    have h3 : 2 ∣ m := by rw [hm1]; exact Nat.dvd_trans h2 (Nat.dvd_trans (Nat.dvd_mul_right l l) (Nat.dvd_mul_right _ m1))
    have := hm.1; omega
  have hld : l ∣ m := by rw [hm1]; exact Nat.dvd_trans (Nat.dvd_mul_right l l) (Nat.dvd_mul_right _ m1)
  have hnd : ¬ l ∣ 2 * d := by
    intro h
    rcases prime_dvd_mul hl h with h2 | h2
    · have := Nat.le_of_dvd (by omega) h2; have := hl.1; omega
    · rcases hd.2 l h2 with h | h
      · have := hl.1; omega
      · rw [h] at hld; exact hm.2.1 (Nat.mod_eq_zero_of_dvd hld)
  have hne := not_dvd_of (d := d) (a := l * l) (b := m1) (by rw [← hm1]; exact hm.2.1)
  refine ⟨?_, hodd, hnd⟩
  rw [hdiv]
  refine ⟨?_, hne.2, ?_⟩
  · have e : l * l * m1 % 4 = m1 % 4 := by
      rw [Nat.mul_mod]
      have : l * l % 4 = 1 := by have := sq_mod8 hodd; omega
      rw [this]; simp
    have := hm.1; omega
  · have := sym_sq L hne.1 hne.2
    rw [← hm1] at this
    rw [← this]; exact hm.2.2

/-- `m ∈ M_d` and a prime `ℓ ∤ 2d` give `ℓ²m ∈ M_d` -/
theorem Mset_mul (hd : IsPrime d) {m l : Nat} (hm : Mset d L m) (hl : IsPrime l) (hnd : ¬ l ∣ 2 * d) :
    Mset d L (l * l * m) := by
  have hodd : l % 2 = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have h2 : 2 ∣ l := by omega
    rcases hl.2 2 h2 with h | h
    · omega
    · exact hnd (by rw [← h]; exact Nat.dvd_mul_right 2 d)
  have hld : ¬ d ∣ l := by
    intro h
    rcases hl.2 d h with h' | h'
    · have := hd.1; omega
    · exact hnd (by rw [← h']; exact Nat.dvd_mul_left d 2)
  have hne : (l * l * m) % d ≠ 0 := by
    intro h0
    have h1 : d ∣ l * l * m := Nat.dvd_of_mod_eq_zero h0
    rcases prime_dvd_mul hd h1 with h2 | h2
    · rcases prime_dvd_mul hd h2 with h3 | h3 <;> exact hld h3
    · exact hm.2.1 (Nat.mod_eq_zero_of_dvd h2)
  have hll : (l * l) % d ≠ 0 := (not_dvd_of (d := d) (a := l * l) (b := m) hne).1
  refine ⟨?_, hne, ?_⟩
  · have e : l * l * m % 4 = m % 4 := by
      rw [Nat.mul_mod]
      have : l * l % 4 = 1 := by have := sq_mod8 hodd; omega
      rw [this]; simp
    have := hm.1; omega
  · rw [sym_sq L hll hm.2.1]; exact hm.2.2

def bq (b : Nat → Rat) (l m : Nat) : Rat := if l * l ∣ m then b (m / (l * l)) else 0

/-- Proposition 2: `b(ℓ²m) + ε(ℓ, m) b(m) + ℓ b(m/ℓ²) = a_ℓ b(m)` for every prime `ℓ ∤ 2d` and `m ∈ M_d`, the last
term present when `ℓ² ∣ m` -/
def Rec (d : Nat) (L : Leg d) (a : Nat → Rat) (ε : Nat → Nat → Rat) (b : Nat → Rat) : Prop :=
  ∀ l m, IsPrime l → ¬ l ∣ 2 * d → Mset d L m →
    b (l * l * m) + ε l m * b m + (l : Rat) * bq b l m = a l * b m

theorem Rec.smul {a ε b} (h : Rec d L a ε b) (c : Rat) : Rec d L a ε (fun m => c * b m) := by
  intro l m hl hnd hm
  have := h l m hl hnd hm
  have e : bq (fun m => c * b m) l m = c * bq b l m := by unfold bq; split <;> simp
  rw [e]; grind

theorem class_div (hd : IsPrime d) {m l : Nat} (hm : Mset d L m) (hl : IsPrime l) (hll : l * l ∣ m) :
    m / (l * l) % 8 = m % 8 := by
  obtain ⟨_, hodd, _⟩ := Mset_div hd hm hl hll
  obtain ⟨m1, hm1⟩ := hll
  have hl0 : 0 < l * l := Nat.mul_pos (by have := hl.1; omega) (by have := hl.1; omega)
  have hdiv : m / (l * l) = m1 := by rw [hm1]; exact Nat.mul_div_cancel_left m1 hl0
  rw [hdiv, hm1, Nat.mul_mod, sq_mod8 hodd]; simp

/-- **Proposition 2 fixes the coefficients.** Two sequences that obey the recursion with the same `a_ℓ` and `ε` and agree at
the fundamental `m` of a set `P ⊆ M_d`, closed under `m ↦ m/ℓ²`, agree on `P`. -/
theorem rec_unique (hd : IsPrime d) {a ε} {b b' : Nat → Rat} (P : Nat → Prop)
    (hP : ∀ m, P m → Mset d L m)
    (hdiv : ∀ m l, P m → IsPrime l → l * l ∣ m → P (m / (l * l)))
    (hb : Rec d L a ε b) (hb' : Rec d L a ε b')
    (hfund : ∀ m, P m → Fund m → b m = b' m) : ∀ m, P m → b m = b' m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro hPm
  by_cases hf : Fund m
  · exact hfund m hPm hf
  · obtain ⟨k, hk2, hk⟩ : ∃ k, 2 ≤ k ∧ k * k ∣ m :=
      Classical.byContradiction fun hc => hf fun k hk2 hk => hc ⟨k, hk2, hk⟩
    obtain ⟨p, hp, hpk⟩ := exists_prime_dvd k hk2
    have hpp : p * p ∣ m := Nat.dvd_trans (Nat.mul_dvd_mul hpk hpk) hk
    obtain ⟨hM1, hodd, hnd⟩ := Mset_div hd (hP m hPm) hp hpp
    have hP1 := hdiv m p hPm hp hpp
    obtain ⟨m1, hm⟩ := hpp
    have hp0 : 0 < p * p := Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)
    have h1 : m / (p * p) = m1 := by rw [hm]; exact Nat.mul_div_cancel_left m1 hp0
    rw [h1] at hM1 hP1
    have h4 : 4 ≤ p * p := Nat.mul_le_mul hp.1 hp.1
    have hm1pos : 1 ≤ m1 := by have := hM1.1; omega
    have hlt : m1 < m := by
      have : 4 * m1 ≤ p * p * m1 := Nat.mul_le_mul_right m1 h4
      omega
    have ihm1 := ih m1 hlt hP1
    have hq : bq b p m1 = bq b' p m1 := by
      unfold bq
      split
      · rename_i hdv
        exact ih _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt) (hdiv m1 p hP1 hp hdv)
      · rfl
    have e1 := hb p m1 hp hnd hM1
    have e2 := hb' p m1 hp hnd hM1
    rw [← hm] at e1 e2
    rw [hq, ihm1] at e1
    grind

/-! ## The sign step -/

/-- the squares of two sums that differ in the sign of `a` agree at `t = 1` only if `a = 0`: `(-a + 1)² = (a + 1)²` -/
theorem sign_forces_zero {a : Rat} (h : (-a + 1) ^ 2 = (a + 1) ^ 2) : a = 0 := by grind

/-- the page's reading: `h(m) = -a g(m)` where `g(m) ≠ 0`, with `(h(m) + g(m))² = (a + 1)² g(m)²` from the relation
for `h + g`, gives `a = 0` -/
theorem mixed_sign {a x y : Rat} (hy : y ≠ 0) (hx : x = -a * y) (h : (x + y) ^ 2 = (a + 1) ^ 2 * y ^ 2) : a = 0 := by
  have : (-a + 1) ^ 2 * y ^ 2 = (a + 1) ^ 2 * y ^ 2 := by rw [← h, hx]; grind
  have h2 : (-a + 1) ^ 2 = (a + 1) ^ 2 := by
    have : ((-a + 1) ^ 2 - (a + 1) ^ 2) * y ^ 2 = 0 := by grind
    grind
  exact sign_forces_zero h2

/-- the squares `x² u² = x₀² y²` and `(x + y)² u² = (x₀ + u)² y²` with `u ≠ 0` force `x u = x₀ y` -/
theorem one_sign {x y x₀ u : Rat} (hu : u ≠ 0) (h1 : x ^ 2 * u ^ 2 = x₀ ^ 2 * y ^ 2)
    (h2 : (x + y) ^ 2 * u ^ 2 = (x₀ + u) ^ 2 * y ^ 2) : x * u = x₀ * y := by
  by_cases hy : y = 0
  · subst hy
    have : (x * u) ^ 2 = 0 := by grind
    grind
  · have : 2 * (y * u) * (x * u - x₀ * y) = 0 := by grind
    grind

/-! ## The hypotheses -/

/-- The inputs of `inert-191.md` at `E`, in the page's form. `V` is `V_d`; `g` is `g₊`, `b` is `H`, `c(m) = c(-m)`
of Theorem C, `n(m)` the integer of `y_{-m} = n(m) P`, `Λ(m) = L(f, χ_{-m}, 1) √m`. -/
structure Hyp (d : Nat) (L : Leg d) where
  a : Nat → Rat
  ε : Nat → Nat → Rat
  g : Nat → Rat
  b : Nat → Rat
  c : Nat → Rat
  n : Nat → Rat
  Λ : Nat → Rat
  κ : Nat → Rat
  tf : Rat
  V : (Nat → Rat) → Prop
  hV_g : V g
  hV_b : V b
  hV_add : ∀ h, V h → V (fun m => h m + g m)
  rec_g : Rec d L a ε g
  rec_b : Rec d L a ε b
  waldspurger : ∀ h, V h → ∀ m m', Mset d L m → Mset d L m' → Fund m → Fund m' → m % 8 = m' % 8 →
    h m ^ 2 * Λ m' = h m' ^ 2 * Λ m
  law190 : ∀ m, Mset d L m → Fund m → Λ m = κ (m % 8) * g m ^ 2
  κ_ne : ∀ m, Mset d L m → κ (m % 8) ≠ 0
  thmC : ∀ m, Mset d L m → n m = c m * tf
  coef : ∀ m, Mset d L m → b m = 2 * c m

namespace Hyp

variable (H : Hyp d L)

/-- Waldspurger's relation and (190) give `h(m)² g(m')² = h(m')² g(m)²` on a class -/
theorem sq_ratio {h : Nat → Rat} (hh : H.V h) {m m' : Nat} (hm : Mset d L m) (hm' : Mset d L m') (fm : Fund m)
    (fm' : Fund m') (hc : m % 8 = m' % 8) : h m ^ 2 * H.g m' ^ 2 = h m' ^ 2 * H.g m ^ 2 := by
  have w := H.waldspurger h hh m m' hm hm' fm fm' hc
  rw [H.law190 m' hm' fm', H.law190 m hm fm, ← hc] at w
  have hk := H.κ_ne m hm
  grind

/-- **Section 3.** On a class, `H(m) = a_C g₊(m)` at the fundamental `m`, with `a_C = H(m₀)/g₊(m₀)` -/
theorem fund_coeff {m0 m : Nat} (h0 : Mset d L m0) (f0 : Fund m0) (hg : H.g m0 ≠ 0) (hm : Mset d L m)
    (fm : Fund m) (hc : m % 8 = m0 % 8) : H.b m = (H.b m0 / H.g m0) * H.g m := by
  have e1 := H.sq_ratio H.hV_b hm h0 fm f0 hc
  have e2 := H.sq_ratio (H.hV_add _ H.hV_b) hm h0 fm f0 hc
  have := one_sign hg e1 (by grind : (H.b m + H.g m) ^ 2 * H.g m0 ^ 2 = (H.b m0 + H.g m0) ^ 2 * H.g m ^ 2)
  grind

/-- **Sections 3 and 4.** At every `m ∈ M_d` of the class of `m₀`, `H(m) = a_C g₊(m)`, by `rec_unique` on the class -/
theorem coeff_class (hd : IsPrime d) {m0 : Nat} (h0 : Mset d L m0) (f0 : Fund m0) (hg : H.g m0 ≠ 0) :
    ∀ m, Mset d L m → m % 8 = m0 % 8 → H.b m = (H.b m0 / H.g m0) * H.g m := by
  intro m hm hc
  exact rec_unique (b' := fun m => (H.b m0 / H.g m0) * H.g m) hd (fun m => Mset d L m ∧ m % 8 = m0 % 8)
    (fun m h => h.1)
    (fun m l hm hl hll => ⟨(Mset_div hd hm.1 hl hll).1, by rw [class_div hd hm.1 hl hll]; exact hm.2⟩)
    H.rec_b (H.rec_g.smul _)
    (fun m hm fm => H.fund_coeff h0 f0 hg hm.1 fm hm.2) m ⟨hm, hc⟩

/-- **(191) on a class.** `n(m) = s_C g₊(m)` at every `m ∈ M_d` of the class of `m₀`, with `s_C = n(m₀)/g₊(m₀)` -/
theorem law191_class (hd : IsPrime d) {m0 : Nat} (h0 : Mset d L m0) (f0 : Fund m0) (hg : H.g m0 ≠ 0) :
    ∀ m, Mset d L m → m % 8 = m0 % 8 → H.n m = (H.n m0 / H.g m0) * H.g m := by
  intro m hm hc
  have e := H.coeff_class hd h0 f0 hg m hm hc
  have n1 := H.thmC m hm
  have n0 := H.thmC m0 h0
  have b1 := H.coef m hm
  have b0 := H.coef m0 h0
  grind

/-- **(W1).** If `H = κ₀ g₊` on `M_d`, then `n(m) = (κ₀ t_f/2) g₊(m)` on all of `M_d`, with no class constant -/
theorem law191_W1 {κ0 : Rat} (hW : ∀ m, Mset d L m → H.b m = κ0 * H.g m) :
    ∀ m, Mset d L m → H.n m = (κ0 * H.tf / 2) * H.g m := by
  intro m hm
  have := H.thmC m hm; have := H.coef m hm; have := hW m hm
  grind

/-- with (W1), the constants of two classes agree: `n(m₀)/g₊(m₀) = n(m₁)/g₊(m₁)` -/
theorem s_eq_of_W1 {κ0 : Rat} (hW : ∀ m, Mset d L m → H.b m = κ0 * H.g m) {m0 m1 : Nat} (h0 : Mset d L m0)
    (h1 : Mset d L m1) (g0 : H.g m0 ≠ 0) (g1 : H.g m1 ≠ 0) : H.n m0 / H.g m0 = H.n m1 / H.g m1 := by
  have a0 := H.law191_W1 hW m0 h0
  have a1 := H.law191_W1 hW m1 h1
  grind

/-- the support condition of `W_d`: `h(m) = 0` unless `m ≡ 0, 3 (mod 4)` and `(-m/d) ≠ -1` -/
def Supp (d : Nat) (L : Leg d) (h : Nat → Rat) : Prop :=
  ∀ m, ¬ (m % 4 = 0 ∨ m % 4 = 3) ∨ (m % d ≠ 0 ∧ L.f (-(m : Int)) = -1) → h m = 0

/-- **(W1) as the page uses it.** If `W_d = ℂ g₊`, then `H ∈ W_d` gives `H = κ₀ g₊`, that is (3.1) on `M_d`, and `law191_W1`
follows: `n(m) = (κ₀ t_f/2) g₊(m)` on all of `M_d` -/
theorem W1_const (W1 : ∀ h, H.V h → Supp d L h → ∃ κ0 : Rat, ∀ m, h m = κ0 * H.g m) (hs : Supp d L H.b) :
    ∃ κ0 : Rat, ∀ m, Mset d L m → H.n m = (κ0 * H.tf / 2) * H.g m := by
  obtain ⟨κ0, hκ⟩ := W1 H.b H.hV_b hs
  exact ⟨κ0, H.law191_W1 (κ0 := κ0) (fun m _ => hκ m)⟩

end Hyp

/-! ## A model at `d = 11` -/

def leg11 (a : Int) : Int :=
  if a % 11 = 1 ∨ a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨ a % 11 = 9 then 1 else if a % 11 = 0 then 0 else -1

theorem leg11_mul (a b : Int) (ha : a % 11 ≠ 0) (hb : b % 11 ≠ 0) : leg11 (a * b) = leg11 a * leg11 b := by
  unfold leg11
  rw [Int.mul_emod a b 11]
  have h1 := Int.emod_nonneg a (by decide : (11 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos a (by decide : (0 : Int) < 11)
  have h3 := Int.emod_nonneg b (by decide : (11 : Int) ≠ 0)
  have h4 := Int.emod_lt_of_pos b (by decide : (0 : Int) < 11)
  generalize a % 11 = x at *
  generalize b % 11 = y at *
  have hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by omega
  have hy : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem leg11_unit (a : Int) (ha : a % 11 ≠ 0) : leg11 a = 1 ∨ leg11 a = -1 := by
  unfold leg11
  by_cases h : a % 11 = 1 ∨ a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨ a % 11 = 9
  · simp [h]
  · simp [h, ha]

def L11 : Leg 11 := ⟨leg11, fun a b ha hb => leg11_mul a b ha hb, fun a ha => leg11_unit a ha⟩

instance : DecidablePred (Mset 11 L11) := fun m => by unfold Mset; infer_instance

theorem isPrime11 : IsPrime 11 := by
  refine ⟨by decide, fun k hk => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hk
  have : ∀ k, k < 12 → k ∣ 11 → k = 1 ∨ k = 11 := by decide
  exact this k (by omega) hk

theorem fund_of_bdd {m B : Nat} (hB : m ≤ B) (h : ∀ k, k < B + 1 → 2 ≤ k → ¬ k * k ∣ m) (h0 : 0 < m) : Fund m :=
  fun k hk hd => h k (by have := Nat.le_of_dvd h0 hd; have := Nat.le_mul_self k; omega) hk hd

theorem fund35 : Fund 35 := fund_of_bdd (B := 35) (by decide) (by decide) (by decide)
theorem fund7 : Fund 7 := fund_of_bdd (B := 7) (by decide) (by decide) (by decide)
theorem fund39 : Fund 39 := fund_of_bdd (B := 39) (by decide) (by decide) (by decide)
theorem not_fund63 : ¬ Fund 63 := fun h => h 3 (by decide) (by decide)

theorem M35 : Mset 11 L11 35 := by decide
theorem M7 : Mset 11 L11 7 := by decide
theorem M39 : Mset 11 L11 39 := by decide
theorem M63 : Mset 11 L11 63 := by decide

theorem odd_of_nd {l : Nat} (hl : IsPrime l) (hnd : ¬ l ∣ 2 * d) : l % 2 = 1 := by
  refine Classical.byContradiction fun hc => ?_
  have h2 : 2 ∣ l := by omega
  rcases hl.2 2 h2 with h | h
  · omega
  · exact hnd (by rw [← h]; exact Nat.dvd_mul_right 2 d)

/-- the model's sequence: `1` on `M_{11}`, `0` elsewhere -/
def mg (m : Nat) : Rat := if Mset 11 L11 m then 1 else 0

theorem mg_of {m : Nat} (h : Mset 11 L11 m) : mg m = 1 := by simp [mg, h]

def mε (l m : Nat) : Rat := if l * l ∣ m then -(l : Rat) else 0

theorem mg_rec : Rec 11 L11 (fun _ => 1) mε mg := by
  intro l m hl hnd hm
  have h1 : mg (l * l * m) = 1 := mg_of (Mset_mul isPrime11 hm hl hnd)
  have h2 : mg m = 1 := mg_of hm
  unfold bq mε
  split
  · rename_i hd
    rw [mg_of (Mset_div isPrime11 hm hl hd).1, h1, h2]; grind
  · rw [h1, h2]; grind

theorem Rec.cls (hd : IsPrime d) {a ε g} (h : Rec d L a ε g) (c : Nat → Rat) :
    Rec d L a ε (fun m => c (m % 8) * g m) := by
  intro l m hl hnd hm
  have h0 := h l m hl hnd hm
  have hodd := odd_of_nd hl hnd
  have e1 : (l * l * m) % 8 = m % 8 := by rw [Nat.mul_mod, sq_mod8 hodd]; simp
  have e : bq (fun m => c (m % 8) * g m) l m = c (m % 8) * bq g l m := by
    unfold bq; split
    · rename_i hdv; show c (m / (l * l) % 8) * g (m / (l * l)) = _; rw [class_div hd hm hl hdv]
    · simp
  show c (l * l * m % 8) * g (l * l * m) + ε l m * (c (m % 8) * g m) + (l : Rat) * _ = a l * (c (m % 8) * g m)
  rw [e1, e]; grind

/-- every hypothesis of `Hyp` holds at `d = 11`: `g₊ = 1` on `M_{11}`, `a_ℓ = 1`, `ε(ℓ, m) = -ℓ [ℓ² ∣ m]`, `s = -2` -/
def model : Hyp 11 L11 where
  a := fun _ => 1
  ε := mε
  g := mg
  b := fun m => -4 * mg m
  c := fun m => -2 * mg m
  n := fun m => -2 * mg m
  Λ := fun m => mg m ^ 2
  κ := fun _ => 1
  tf := 1
  V := fun h => ∃ k : Rat, ∀ m, h m = k * mg m
  hV_g := ⟨1, fun m => by simp⟩
  hV_b := ⟨-4, fun m => rfl⟩
  hV_add := fun h ⟨k, hk⟩ => ⟨k + 1, fun m => by show h m + mg m = _; rw [hk m]; grind⟩
  rec_g := mg_rec
  rec_b := mg_rec.smul (-4)
  waldspurger := fun h ⟨k, hk⟩ m m' hm hm' _ _ _ => by
    show h m ^ 2 * mg m' ^ 2 = h m' ^ 2 * mg m ^ 2
    rw [hk m, hk m', mg_of hm, mg_of hm']
  law190 := fun m _ _ => by simp
  κ_ne := fun _ _ => by grind
  thmC := fun m _ => by grind
  coef := fun m _ => by grind

theorem model_s3 : model.n 35 / model.g 35 = -2 := by
  show -2 * mg 35 / mg 35 = -2
  rw [mg_of M35]; grind

theorem model_s7 : model.n 7 / model.g 7 = -2 := by
  show -2 * mg 7 / mg 7 = -2
  rw [mg_of M7]; grind

/-- the theorem on the model, class `3` and class `7`: `n(m) = -2 g₊(m)` at every `m ∈ M_{11}` -/
theorem model_law191 (m : Nat) (hm : Mset 11 L11 m) : model.n m = -2 * model.g m := by
  have h8 : m % 8 = 3 ∨ m % 8 = 7 := by have := hm.1; omega
  rcases h8 with h | h
  · have := model.law191_class isPrime11 M35 fund35 (by show mg 35 ≠ 0; rw [mg_of M35]; grind) m hm (by omega)
    rw [this, model_s3]
  · have := model.law191_class isPrime11 M7 fund7 (by show mg 7 ≠ 0; rw [mg_of M7]; grind) m hm (by omega)
    rw [this, model_s7]

/-! ## `s₃ ≠ s₇` is possible without (W1) -/

def cl (m : Nat) : Rat := if m % 8 = 3 then 1 else 2

/-- a model where `H = g₊` on the class 3 and `2 g₊` on the class 7: the constants `s₃ = 1/2` and `s₇ = 1` differ -/
def modelB : Hyp 11 L11 where
  a := fun _ => 1
  ε := mε
  g := mg
  b := fun m => cl m * mg m
  c := fun m => cl m * mg m / 2
  n := fun m => cl m * mg m / 2
  Λ := fun m => mg m ^ 2
  κ := fun _ => 1
  tf := 1
  V := fun h => ∃ k3 k7 : Rat, ∀ m, h m = (if m % 8 = 3 then k3 else k7) * mg m
  hV_g := ⟨1, 1, fun m => by simp⟩
  hV_b := ⟨1, 2, fun m => rfl⟩
  hV_add := fun h ⟨k3, k7, hk⟩ => ⟨k3 + 1, k7 + 1, fun m => by show h m + mg m = _; rw [hk m]; split <;> grind⟩
  rec_g := mg_rec
  rec_b := mg_rec.cls isPrime11 (fun r => if r = 3 then 1 else 2)
  waldspurger := fun h ⟨k3, k7, hk⟩ m m' hm hm' _ _ hc => by
    show h m ^ 2 * mg m' ^ 2 = h m' ^ 2 * mg m ^ 2
    rw [hk m, hk m', mg_of hm, mg_of hm', hc]
  law190 := fun m _ _ => by simp
  κ_ne := fun _ _ => by grind
  thmC := fun m _ => by grind
  coef := fun m _ => by grind

/-- nothing in the hypotheses of the page links the constants of the two classes: here `s₃ ≠ s₇` -/
theorem no_link : modelB.g 35 ≠ 0 ∧ modelB.g 7 ≠ 0 ∧ modelB.n 35 / modelB.g 35 ≠ modelB.n 7 / modelB.g 7 := by
  refine ⟨by show mg 35 ≠ 0; rw [mg_of M35]; grind, by show mg 7 ≠ 0; rw [mg_of M7]; grind, ?_⟩
  show cl 35 * mg 35 / 2 / mg 35 ≠ cl 7 * mg 7 / 2 / mg 7
  rw [mg_of M35, mg_of M7]
  have h1 : cl 35 = 1 := by simp [cl]
  have h2 : cl 7 = 2 := by simp [cl]
  rw [h1, h2]; grind

/-! ## Mutants -/

def mg' (m : Nat) : Rat := if m = 39 then -1 else mg m

theorem mg'_sq {m : Nat} (h : Mset 11 L11 m) : mg' m ^ 2 = 1 := by
  unfold mg'; split
  · grind
  · rw [mg_of h]; grind

/-- without the closure of `V_d` under `h ↦ h + g₊`, the relation of Waldspurger holds for `V = {g₊, g₊'}`, where `g₊'`
changes sign at `m = 39` of the class 7, and `g₊'` is not `a g₊` on that class -/
theorem mutant_closure :
    (∀ h, (h = mg ∨ h = mg') → ∀ m m', Mset 11 L11 m → Mset 11 L11 m' →
      h m ^ 2 * mg m' ^ 2 = h m' ^ 2 * mg m ^ 2) ∧ mg' 39 ≠ (mg' 7 / mg 7) * mg 39 := by
  refine ⟨fun h hh m m' hm hm' => ?_, ?_⟩
  · have e : h m ^ 2 = 1 ∧ h m' ^ 2 = 1 := by
      rcases hh with rfl | rfl
      · rw [mg_of hm, mg_of hm']; grind
      · exact ⟨mg'_sq hm, mg'_sq hm'⟩
    rw [e.1, e.2, mg_of hm, mg_of hm']
  · have h7 : mg' 7 = 1 := by simp [mg', mg_of M7]
    rw [h7, mg_of M7, mg_of M39]
    simp [mg']; grind

/-- without agreement at the fundamental `m`, `rec_unique` fails: `g₊` and `0` obey the recursion -/
theorem mutant_agree : Rec 11 L11 (fun _ => 1) mε mg ∧ Rec 11 L11 (fun _ => 1) mε (fun m => 0 * mg m) ∧
    mg 35 ≠ 0 * mg 35 := by
  refine ⟨mg_rec, mg_rec.smul 0, ?_⟩
  rw [mg_of M35]; grind

def mgb (m : Nat) : Rat := if m = 63 then 0 else mg m

theorem isPrime3 : IsPrime 3 := by
  refine ⟨by decide, fun k hk => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hk
  have : ∀ k, k < 4 → k ∣ 3 → k = 1 ∨ k = 3 := by decide
  exact this k (by omega) hk

/-- without the recursion for one sequence, `rec_unique` fails: `mgb` agrees with `g₊` at every fundamental `m`
and not at `63 = 9 · 7`, and it violates the recursion at `ℓ = 3`, `m = 7` -/
theorem mutant_rec : (∀ m, Fund m → mgb m = mg m) ∧ mgb 63 ≠ mg 63 ∧ ¬ Rec 11 L11 (fun _ => 1) mε mgb := by
  refine ⟨fun m hf => ?_, ?_, fun h => ?_⟩
  · unfold mgb; split
    · rename_i e; subst e; exact absurd hf not_fund63
    · rfl
  · unfold mgb; rw [mg_of M63]; simp
  · have := h 3 7 isPrime3 (by decide) M7
    simp [bq, mε, mgb, mg_of M7] at this
    grind

end ThetaLaws.Ternary.Inert191

#print axioms ThetaLaws.Ternary.Inert191.exists_prime_dvd
#print axioms ThetaLaws.Ternary.Inert191.prime_dvd_mul
#print axioms ThetaLaws.Ternary.Inert191.sq_mod8
#print axioms ThetaLaws.Ternary.Inert191.nat_mod_ne
#print axioms ThetaLaws.Ternary.Inert191.neg_mod_ne
#print axioms ThetaLaws.Ternary.Inert191.not_dvd_of
#print axioms ThetaLaws.Ternary.Inert191.sym_sq
#print axioms ThetaLaws.Ternary.Inert191.Mset_div
#print axioms ThetaLaws.Ternary.Inert191.Mset_mul
#print axioms ThetaLaws.Ternary.Inert191.Rec.smul
#print axioms ThetaLaws.Ternary.Inert191.class_div
#print axioms ThetaLaws.Ternary.Inert191.rec_unique
#print axioms ThetaLaws.Ternary.Inert191.sign_forces_zero
#print axioms ThetaLaws.Ternary.Inert191.mixed_sign
#print axioms ThetaLaws.Ternary.Inert191.one_sign
#print axioms ThetaLaws.Ternary.Inert191.Hyp.sq_ratio
#print axioms ThetaLaws.Ternary.Inert191.Hyp.fund_coeff
#print axioms ThetaLaws.Ternary.Inert191.Hyp.coeff_class
#print axioms ThetaLaws.Ternary.Inert191.Hyp.law191_class
#print axioms ThetaLaws.Ternary.Inert191.Hyp.law191_W1
#print axioms ThetaLaws.Ternary.Inert191.Hyp.s_eq_of_W1
#print axioms ThetaLaws.Ternary.Inert191.Hyp.W1_const
#print axioms ThetaLaws.Ternary.Inert191.leg11_mul
#print axioms ThetaLaws.Ternary.Inert191.leg11_unit
#print axioms ThetaLaws.Ternary.Inert191.isPrime11
#print axioms ThetaLaws.Ternary.Inert191.fund_of_bdd
#print axioms ThetaLaws.Ternary.Inert191.fund35
#print axioms ThetaLaws.Ternary.Inert191.fund7
#print axioms ThetaLaws.Ternary.Inert191.fund39
#print axioms ThetaLaws.Ternary.Inert191.not_fund63
#print axioms ThetaLaws.Ternary.Inert191.M35
#print axioms ThetaLaws.Ternary.Inert191.M7
#print axioms ThetaLaws.Ternary.Inert191.M39
#print axioms ThetaLaws.Ternary.Inert191.M63
#print axioms ThetaLaws.Ternary.Inert191.odd_of_nd
#print axioms ThetaLaws.Ternary.Inert191.mg_of
#print axioms ThetaLaws.Ternary.Inert191.mg_rec
#print axioms ThetaLaws.Ternary.Inert191.Rec.cls
#print axioms ThetaLaws.Ternary.Inert191.model_s3
#print axioms ThetaLaws.Ternary.Inert191.model_s7
#print axioms ThetaLaws.Ternary.Inert191.model_law191
#print axioms ThetaLaws.Ternary.Inert191.no_link
#print axioms ThetaLaws.Ternary.Inert191.mg'_sq
#print axioms ThetaLaws.Ternary.Inert191.mutant_closure
#print axioms ThetaLaws.Ternary.Inert191.mutant_agree
#print axioms ThetaLaws.Ternary.Inert191.isPrime3
#print axioms ThetaLaws.Ternary.Inert191.mutant_rec
