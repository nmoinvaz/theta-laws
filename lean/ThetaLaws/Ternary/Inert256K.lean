/-!
# Law (256): Theorem K and the assembly of Step 7 from three base cases

`inert-256.md`, Steps 7 and 8. Classes of `n` are `c = x₁ + 2x₂ + 4x₃`, with `x₁ = [n ≡ 3 (mod 4)]`,
`x₂ = [n ≡ ±3 (mod 8)]` and `x₃ = [(n/q) = -1]`. The class at 2 is `c % 4`, the class at `q` is `c / 4`.

Step 8 (d): a function on `{1, 3, 5, 7}` with `f(u) + f(5u)` constant is affine (`affine4`). Step 8 (a) to (c): the
identity between two classes, with local terms `Φ₂` and `Φq` that vanish on equal classes and take the constants
`a₂`, `a₃` on `(u, 5u)` and `(e, εe)`, makes the class function `κ` affine (`affine8`), and with `a₃ = b₃` given the
three classes `0, e₁, e₂` fix all eight (`three_base`). `Twist8` is the identity of (a) and (b), `Isog8` the facts of
(b) and (c) and `Reps8` that every class holds a member of the family, all hypotheses. `law_of_three` takes `α* = α u*`
(`Shift8`, from part 3) and concludes the law of Theorem K from three base cases and `b₃`. `Table3` is the data check.
-/

namespace ThetaLaws.Ternary.Inert256K

/-! ## The algebra of Step 8 -/

theorem cases8 {c : Nat} (h : c < 8) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega

theorem affine4 (f : Nat → Nat) (a : Nat) (h : ∀ u, u < 4 → (f u + f ((u + 2) % 4)) % 2 = a % 2) :
    ∀ u, u < 4 → f u % 2 = (f 0 + (f 1 + f 0) * (u % 2) + a * (u / 2)) % 2 := by
  have h0 : (f 0 + f 2) % 2 = a % 2 := h 0 (by decide)
  have h1 : (f 1 + f 3) % 2 = a % 2 := h 1 (by decide)
  intro u hu
  rcases cases8 (by omega : u < 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | (exfalso; omega)

/-- `Φ₂`, `Φq` vanish on equal classes and take the constants `a₂`, `a₃` on `(u, 5u)` and `(e, εe)` -/
structure Isog8 (Φ₂ Φq : Nat → Nat → Nat) (a₂ a₃ : Nat) : Prop where
  same₂ : ∀ u, u < 4 → Φ₂ u u % 2 = 0
  sameq : ∀ e, e < 2 → Φq e e % 2 = 0
  isog₂ : ∀ u, u < 4 → Φ₂ u ((u + 2) % 4) % 2 = a₂ % 2
  isogq : ∀ e, e < 2 → Φq e ((e + 1) % 2) % 2 = a₃ % 2

/-- Step 8 (a) and (b): `κ_{c₀} + κ_c = Φ₂(c₀₂, c₂) + Φq(c₀q, c_q)` -/
def Cross (κ : Nat → Nat) (Φ₂ Φq : Nat → Nat → Nat) : Prop :=
  ∀ c₀ c, c₀ < 8 → c < 8 → (κ c₀ + κ c) % 2 = (Φ₂ (c₀ % 4) (c % 4) + Φq (c₀ / 4) (c / 4)) % 2

theorem cross_pair {κ : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ a₃ : Nat} (hκ : Cross κ Φ₂ Φq)
    (hI : Isog8 Φ₂ Φq a₂ a₃) :
    (∀ u, u < 4 → (κ u + κ ((u + 2) % 4)) % 2 = a₂ % 2) ∧ ∀ u, u < 4 → (κ u + κ (u + 4)) % 2 = a₃ % 2 := by
  constructor
  · intro u hu
    have h := hκ u ((u + 2) % 4) (by omega) (by omega)
    have e1 : u % 4 = u := by omega
    have e2 : (u + 2) % 4 % 4 = (u + 2) % 4 := by omega
    have e3 : u / 4 = 0 := by omega
    have e4 : (u + 2) % 4 / 4 = 0 := by omega
    rw [e1, e2, e3, e4] at h
    have i1 := hI.isog₂ u hu
    have i2 := hI.sameq 0 (by decide)
    omega
  · intro u hu
    have h := hκ u (u + 4) (by omega) (by omega)
    have e1 : (u + 4) % 4 = u := by omega
    have e2 : u % 4 = u := by omega
    have e3 : u / 4 = 0 := by omega
    have e4 : (u + 4) / 4 = 1 := by omega
    rw [e1, e2, e3, e4] at h
    have i1 := hI.same₂ u hu
    have i2 := hI.isogq 0 (by decide)
    simp only [Nat.reduceAdd, Nat.reduceMod] at i2
    omega

/-- Theorem K, part 1: `κ_c = A + b₁x₁ + a₂x₂ + a₃x₃` with `A = κ₀`, `b₁ = κ₁ + κ₀` -/
theorem affine8 {κ : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ a₃ : Nat} (hκ : Cross κ Φ₂ Φq)
    (hI : Isog8 Φ₂ Φq a₂ a₃) :
    ∀ c, c < 8 → κ c % 2 = (κ 0 + (κ 1 + κ 0) * (c % 2) + a₂ * (c / 2 % 2) + a₃ * (c / 4)) % 2 := by
  obtain ⟨hf, hg⟩ := cross_pair hκ hI
  have f0 : (κ 0 + κ 2) % 2 = a₂ % 2 := hf 0 (by decide)
  have f1 : (κ 1 + κ 3) % 2 = a₂ % 2 := hf 1 (by decide)
  have g0 : (κ 0 + κ 4) % 2 = a₃ % 2 := hg 0 (by decide)
  have g1 : (κ 1 + κ 5) % 2 = a₃ % 2 := hg 1 (by decide)
  have g2 : (κ 2 + κ 6) % 2 = a₃ % 2 := hg 2 (by decide)
  have g3 : (κ 3 + κ 7) % 2 = a₃ % 2 := hg 3 (by decide)
  intro c hc
  rcases cases8 hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

/-- Theorem K, part 4: with `a₃` given, the classes `0, e₁, e₂` fix `κ_c` at all eight -/
theorem three_base {κ κ' : Nat → Nat} {Φ₂ Φq Φ₂' Φq' : Nat → Nat → Nat} {a₂ a₂' a₃ : Nat}
    (hκ : Cross κ Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ a₃) (hκ' : Cross κ' Φ₂' Φq') (hI' : Isog8 Φ₂' Φq' a₂' a₃)
    (h0 : κ 0 % 2 = κ' 0 % 2) (h1 : κ 1 % 2 = κ' 1 % 2) (h2 : κ 2 % 2 = κ' 2 % 2) :
    ∀ c, c < 8 → κ c % 2 = κ' c % 2 := by
  intro c hc
  have A := affine8 hκ hI c hc
  have B := affine8 hκ' hI' c hc
  have A2 := affine8 hκ hI 2 (by decide)
  have B2 := affine8 hκ' hI' 2 (by decide)
  rcases cases8 hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at A B A2 B2 <;>
    omega

/-! ## The family and its classes -/

/-- the Euler symbol `a^((q - 1)/2) mod q` -/
def euler (q a : Nat) : Nat := a ^ ((q - 1) / 2) % q

/-- `n` of `m = qn` or `4qn` -/
def npart (q m : Nat) : Nat := if m % 2 = 1 then m / q else m / 4 / q

/-- the class `x₁ + 2x₂ + 4x₃` of `m`, from `n = npart q m` -/
def xcls (q m : Nat) : Nat :=
  (if npart q m % 4 = 3 then 1 else 0) + 2 * (if npart q m % 8 = 3 ∨ npart q m % 8 = 5 then 1 else 0) +
    4 * (if euler q (npart q m) = 1 then 0 else 1)

theorem xcls_lt (q m : Nat) : xcls q m < 8 := by
  unfold xcls
  repeat' split
  all_goals omega

/-- Steps 3 to 6 and (a), (b) of Step 8: for members of the family in any two classes,
`t(-m) + t(-m₀) ≡ n(m) + n(m₀) + Φ₂ + Φq`, with `t` the bit of the Cassels–Tate pairing and `n` the count of the
primes of `n` in `𝒮(α)` -/
def Twist8 (Fam : Nat → Prop) (q : Nat) (t n : Nat → Nat) (Φ₂ Φq : Nat → Nat → Nat) : Prop :=
  ∀ m m₀, Fam m → Fam m₀ →
    (t m + t m₀) % 2 =
      (n m + n m₀ + Φ₂ (xcls q m₀ % 4) (xcls q m % 4) + Φq (xcls q m₀ / 4) (xcls q m / 4)) % 2

/-- every class of the eight holds a member of the family (Step 8 (b), by Chebotarev) -/
def Reps8 (Fam : Nat → Prop) (q : Nat) : Prop := ∃ rep : Nat → Nat, ∀ c, c < 8 → Fam (rep c) ∧ xcls q (rep c) = c

/-- the three base cases `tbl c = (m, t, n)` of the classes `0, e₁, e₂` -/
def Base256K (Fam : Nat → Prop) (t n : Nat → Nat) (tbl : Nat → Nat × Nat × Nat) : Prop :=
  ∀ c, c < 3 → Fam (tbl c).1 ∧ t (tbl c).1 = (tbl c).2.1 ∧ n (tbl c).1 = (tbl c).2.2

/-- Theorem K, part 3: `α* = α u*` has the count `n' ≡ n + b₁x₁ + b₂x₂ + b₃x₃` on the class of `m` -/
def Shift8 (Fam : Nat → Prop) (q : Nat) (n n' : Nat → Nat) (b₁ b₂ b₃ : Nat) : Prop :=
  ∀ m, Fam m → n' m % 2 = (n m + b₁ * (xcls q m % 2) + b₂ * (xcls q m / 2 % 2) + b₃ * (xcls q m / 4)) % 2

/-- the data of a pair: the eight base cases `(m, t, n)` by class, with `κ = A` at `m = q*`, `n = 0` there, the
classes of the `m`, and the values of `κ_c = t + n` equal to `A + b₁x₁ + b₂x₂ + b₃x₃` -/
def Table3 (q A b₁ b₂ b₃ : Nat) (tbl : Nat → Nat × Nat × Nat) : Prop :=
  A < 2 ∧ b₁ < 2 ∧ b₂ < 2 ∧ b₃ < 2 ∧ (tbl 0).1 = (if q % 4 = 3 then q else 4 * q) ∧ (tbl 0).2.2 = 0 ∧
    ∀ c, c < 8 → xcls q (tbl c).1 = c ∧ (tbl c).2.1 < 2 ∧
      ((tbl c).2.1 + (tbl c).2.2) % 2 = (A + b₁ * (c % 2) + b₂ * (c / 2 % 2) + b₃ * (c / 4)) % 2

theorem kappa_same {Fam : Nat → Prop} {q : Nat} {t n : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ a₃ : Nat}
    (hT : Twist8 Fam q t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ a₃) {m m' : Nat} (hm : Fam m) (hm' : Fam m')
    (hc : xcls q m = xcls q m') : (t m + n m) % 2 = (t m' + n m') % 2 := by
  have h := hT m m' hm hm'
  rw [← hc] at h
  have l := xcls_lt q m
  have i1 := hI.same₂ (xcls q m % 4) (by omega)
  have i2 := hI.sameq (xcls q m / 4) (by omega)
  omega

/-- Theorem K, parts 1 and 4, for every member of the family: `κ(m) = κ₀ + (κ₁ + κ₀)x₁ + a₂x₂ + a₃x₃`,
`κ_i` the value at the base case of the class `i` -/
theorem kappa_affine {Fam : Nat → Prop} {q : Nat} {t n : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ a₃ : Nat}
    {tbl : Nat → Nat × Nat × Nat} (hT : Twist8 Fam q t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ a₃)
    (hB : Base256K Fam t n tbl) (hR : Reps8 Fam q) (hcl : ∀ c, c < 3 → xcls q (tbl c).1 = c)
    {m : Nat} (hm : Fam m) :
    (t m + n m) % 2 =
      (((tbl 0).2.1 + (tbl 0).2.2) + (((tbl 1).2.1 + (tbl 1).2.2) + ((tbl 0).2.1 + (tbl 0).2.2)) * (xcls q m % 2) +
        a₂ * (xcls q m / 2 % 2) + a₃ * (xcls q m / 4)) % 2 := by
  obtain ⟨rep, hrep⟩ := hR
  have hX : Cross (fun c => (t (rep c) + n (rep c)) % 2) Φ₂ Φq := by
    intro c₀ c h0 h1
    have := hT (rep c) (rep c₀) (hrep c h1).1 (hrep c₀ h0).1
    rw [(hrep c h1).2, (hrep c₀ h0).2] at this
    show ((t (rep c₀) + n (rep c₀)) % 2 + (t (rep c) + n (rep c)) % 2) % 2 = _
    omega
  have hA := affine8 hX hI (xcls q m) (xcls_lt q m)
  have key : ∀ c, c < 3 → (t (tbl c).1 + n (tbl c).1) % 2 = (t (rep c) + n (rep c)) % 2 := fun c hc =>
    kappa_same hT hI (hB c hc).1 (hrep c (by omega)).1 (by rw [hcl c hc, (hrep c (by omega)).2])
  have hm' := kappa_same hT hI hm (hrep _ (xcls_lt q m)).1 (by rw [(hrep _ (xcls_lt q m)).2])
  have k0 := key 0 (by decide)
  have k1 := key 1 (by decide)
  have e0 := (hB 0 (by decide)).2
  have e1 := (hB 1 (by decide)).2
  rw [e0.1, e0.2] at k0
  rw [e1.1, e1.2] at k1
  have l := xcls_lt q m
  generalize xcls q m = c at *
  rcases cases8 l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hA ⊢ <;>
    omega

/-- Theorem K and Step 7 at one pair: the three base cases `x = 0, e₁, e₂`, `b₃` and the shift to `α* = α u*`
give `t(-m) + n'(m) ≡ κ = [s(q*) = 2]` for every member `m` of the family -/
theorem law_of_three {Fam : Nat → Prop} {q : Nat} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ A b₁ b₂ b₃ : Nat}
    {tbl : Nat → Nat × Nat × Nat} (hT : Twist8 Fam q t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ b₃)
    (hB : Base256K Fam t n tbl) (hR : Reps8 Fam q) (hS : Shift8 Fam q n n' b₁ b₂ b₃)
    (hD : Table3 q A b₁ b₂ b₃ tbl) {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = A := by
  obtain ⟨hA, hb1, hb2, hb3, -, -, hrow⟩ := hD
  have hcl : ∀ c, c < 3 → xcls q (tbl c).1 = c := fun c hc => (hrow c (by omega)).1
  have K := kappa_affine hT hI hB hR hcl hm
  have S := hS m hm
  have k2 := kappa_affine hT hI hB hR hcl (hB 2 (by decide)).1
  rw [hcl 2 (by decide)] at k2
  have e2 := (hB 2 (by decide)).2
  rw [e2.1, e2.2] at k2
  have r0 := (hrow 0 (by decide)).2.2
  have r1 := (hrow 1 (by decide)).2.2
  have r2 := (hrow 2 (by decide)).2.2
  have l := xcls_lt q m
  simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at r0 r1 r2 k2
  generalize xcls q m = c at *
  rcases (by omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;> rcases (by omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl <;>
    rcases (by omega : b₃ = 0 ∨ b₃ = 1) with rfl | rfl <;>
    rcases cases8 l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at K S ⊢ <;>
    omega

theorem lin_twist (A b₁ b₂ b₃ c c₀ n n₀ : Nat) (h1 : b₁ < 2) (h2 : b₂ < 2) (h3 : b₃ < 2) (_ : c < 8)
    (_ : c₀ < 8) :
    ((A + (b₁ * (c % 2) + b₂ * (c / 2 % 2) + b₃ * (c / 4)) + n) % 2 +
        (A + (b₁ * (c₀ % 2) + b₂ * (c₀ / 2 % 2) + b₃ * (c₀ / 4)) + n₀) % 2) % 2 =
      (n + n₀ + (b₁ * (c₀ % 4 % 2 + c % 4 % 2) + b₂ * (c₀ % 4 / 2 + c % 4 / 2)) + b₃ * (c₀ / 4 + c / 4)) % 2 := by
  rcases (by omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;> rcases (by omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl <;>
    rcases (by omega : b₃ = 0 ∨ b₃ = 1) with rfl | rfl <;> omega

theorem lin_isog (b₁ b₂ b₃ : Nat) (h1 : b₁ < 2) (h2 : b₂ < 2) (h3 : b₃ < 2) :
    Isog8 (fun u u' => b₁ * (u % 2 + u' % 2) + b₂ * (u / 2 + u' / 2)) (fun e e' => b₃ * (e + e')) b₂ b₃ := by
  rcases (by omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;> rcases (by omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl <;>
    rcases (by omega : b₃ = 0 ∨ b₃ = 1) with rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- the hypotheses of `law_of_three` hold together at every table: `t = A + b·x + n` with `n` supported on the
three base cases, `Φ₂`, `Φq` the linear parts, and `n'` the shifted count -/
theorem model_of_table {q A b₁ b₂ b₃ : Nat} {tbl : Nat → Nat × Nat × Nat} (h : Table3 q A b₁ b₂ b₃ tbl) :
    ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
      Twist8 Fam q t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ b₃ ∧ Base256K Fam t n tbl ∧ Reps8 Fam q ∧
        Shift8 Fam q n n' b₁ b₂ b₃ := by
  obtain ⟨hA, hb1, hb2, hb3, -, -, hrow⟩ := h
  let n : Nat → Nat := fun m =>
    if m = (tbl 0).1 then (tbl 0).2.2 else if m = (tbl 1).1 then (tbl 1).2.2
      else if m = (tbl 2).1 then (tbl 2).2.2 else 0
  let lin : Nat → Nat := fun m => b₁ * (xcls q m % 2) + b₂ * (xcls q m / 2 % 2) + b₃ * (xcls q m / 4)
  have d10 : (tbl 1).1 ≠ (tbl 0).1 := fun e => by
    have h1 := (hrow 1 (by decide)).1
    have h0 := (hrow 0 (by decide)).1
    rw [e] at h1
    omega
  have d20 : (tbl 2).1 ≠ (tbl 0).1 := fun e => by
    have h1 := (hrow 2 (by decide)).1
    have h0 := (hrow 0 (by decide)).1
    rw [e] at h1
    omega
  have d21 : (tbl 2).1 ≠ (tbl 1).1 := fun e => by
    have h1 := (hrow 2 (by decide)).1
    have h0 := (hrow 1 (by decide)).1
    rw [e] at h1
    omega
  have n0 : n (tbl 0).1 = (tbl 0).2.2 := by simp [n]
  have n1 : n (tbl 1).1 = (tbl 1).2.2 := by simp [n, d10]
  have n2 : n (tbl 2).1 = (tbl 2).2.2 := by simp [n, d20, d21]
  have hn : ∀ c, c < 3 → n (tbl c).1 = (tbl c).2.2 := fun c hc => by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact n0
    · exact n1
    · exact n2
  refine ⟨fun _ => True, fun m => (A + lin m + n m) % 2, n, fun m => (n m + lin m) % 2,
    fun u u' => b₁ * (u % 2 + u' % 2) + b₂ * (u / 2 + u' / 2), fun e e' => b₃ * (e + e'), b₂, ?_,
    lin_isog b₁ b₂ b₃ hb1 hb2 hb3, ?_, ?_, ?_⟩
  · intro m m₀ _ _
    have := lin_twist A b₁ b₂ b₃ (xcls q m) (xcls q m₀) (n m) (n m₀) hb1 hb2 hb3 (xcls_lt q m) (xcls_lt q m₀)
    exact this
  · intro c hc
    refine ⟨trivial, ?_, hn c hc⟩
    have hx := hrow c (by omega)
    show (A + (b₁ * (xcls q (tbl c).1 % 2) + b₂ * (xcls q (tbl c).1 / 2 % 2) + b₃ * (xcls q (tbl c).1 / 4)) +
      n (tbl c).1) % 2 = _
    rw [hn c hc, hx.1]
    omega
  · exact ⟨fun c => (tbl c).1, fun c hc => ⟨trivial, (hrow c hc).1⟩⟩
  · intro m _
    show (n m + (b₁ * (xcls q m % 2) + b₂ * (xcls q m / 2 % 2) + b₃ * (xcls q m / 4))) % 2 % 2 =
      (n m + b₁ * (xcls q m % 2) + b₂ * (xcls q m / 2 % 2) + b₃ * (xcls q m / 4)) % 2
    omega

end ThetaLaws.Ternary.Inert256K

#print axioms ThetaLaws.Ternary.Inert256K.affine4
#print axioms ThetaLaws.Ternary.Inert256K.affine8
#print axioms ThetaLaws.Ternary.Inert256K.three_base
#print axioms ThetaLaws.Ternary.Inert256K.kappa_same
#print axioms ThetaLaws.Ternary.Inert256K.kappa_affine
#print axioms ThetaLaws.Ternary.Inert256K.law_of_three
#print axioms ThetaLaws.Ternary.Inert256K.model_of_table
