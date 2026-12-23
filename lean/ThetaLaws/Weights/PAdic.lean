import ThetaLaws.Weights.Basic
import ThetaLaws.Weights.TwoAdicSeq

/-!
# The algebra of `proofs/weights-p-adic.md`

Congruences in `𝔇` are `Dv p m (x - y)` in a commutative ring standing for `𝔇`; residues of `p`-adic units that
lie in `ℤ_p` are integers mod `p`. The measure of Hida–Tilouine, the local constants of Tate and Betina–Hsieh,
and Lemma H's formal-group input enter as hypotheses.
-/

namespace ThetaLaws.Weights.PAdic

open Lean.Grind ThetaLaws.Weights ThetaLaws.Weights.TwoAdicSeq

/-! ## Steps 1, 2, 5 and 6 of Theorem W: arithmetic -/

/-- **Step 1**: `4 ∣ 2(p - 1)` for odd `p`, so `(v/v̄)^{p-1} = v^{2(p-1)} = 1` for a unit with `v⁴ = 1`, and
`ε^{2(p-1)} = 1` over `ℚ(i)` -/
theorem step1_four_dvd (p : Nat) (hp : p % 2 = 1) : 4 ∣ 2 * (p - 1) := ⟨(p - 1) / 2, by omega⟩

theorem step1_unit_pow {α : Type} [CommRing α] (v : α) (h4 : v ^ 4 = 1) (p : Nat) (hp : p % 2 = 1) :
    v ^ (2 * (p - 1)) = 1 := by
  obtain ⟨c, hc⟩ := step1_four_dvd p hp
  rw [hc]
  clear hc
  induction c with
  | zero => rw [Semiring.pow_zero]
  | succ c ih => rw [show 4 * (c + 1) = 4 * c + 4 by omega, Semiring.pow_add, ih, h4]; grind

/-- **Step 1** and **Lemma R**: `β^j β̄^{-(j+1)}` at `j = j₀ + m` is `β^{j₀} β̄^{-(j₀+1)} (β/β̄)^m`, with `y = β̄⁻¹` -/
theorem mul_pow' {α : Type} [CommRing α] (x y : α) (m : Nat) : (x * y) ^ m = x ^ m * y ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ m ih => rw [Semiring.pow_succ, ih, Semiring.pow_succ, Semiring.pow_succ]; grind

theorem step1_shift {α : Type} [CommRing α] (x y : α) (j0 m : Nat) :
    x ^ (j0 + m) * y ^ (j0 + m + 1) = x ^ j0 * y ^ (j0 + 1) * (x * y) ^ m := by
  rw [mul_pow', Semiring.pow_add, show j0 + m + 1 = (j0 + 1) + m by omega, Semiring.pow_add]; grind

/-- **Lemma R**: the factor `i^{±(2j+1)}` at infinity changes by `i^{±2(p-1)} = (-1)^{p-1} = 1` -/
theorem lemmaR_infinity {α : Type} [CommRing α] (i : α) (hi : i * i = -1) (p : Nat) (hp : p % 2 = 1) :
    i ^ (2 * (p - 1)) = 1 :=
  step1_unit_pow i (by rw [show (4 : Nat) = 2 + 2 from rfl, Semiring.pow_add, Semiring.pow_two]; grind) p hp

/-- **Step 2**: the avatar of `χ = (β/β̄)^{p-1}` is `≡ 1 (mod p)` at every Frobenius, as both `i_p(β)` and
`i_p(β̄)` are in `ℤ_p^×`: `b^{p-1} ≡ c^{p-1} ≡ 1` by Fermat -/
theorem step2_avatar {p b c : Nat} (hp : IsPrime p) (hb : ¬ p ∣ b) (hc : ¬ p ∣ c) :
    b ^ (p - 1) % p = 1 ∧ c ^ (p - 1) % p = 1 := ⟨fermat hp hb, fermat hp hc⟩

/-- **Step 6**, Euler's criterion as the page uses it: `κ = y^{(p-1)/2} ≡ ±1 (mod p)` for a `p`-unit `y` -/
theorem step6_euler {p y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hy : ¬ p ∣ y) :
    y ^ ((p - 1) / 2) % p = 1 ∨ y ^ ((p - 1) / 2) % p = p - 1 := by
  have hf := fermat hp hy
  have hp2 := hp.1
  have h2 : p - 1 = (p - 1) / 2 * 2 := by omega
  have hz2 : (y ^ ((p - 1) / 2) % p) * (y ^ ((p - 1) / 2) % p) % p = 1 := by
    rw [← Nat.mul_mod, ← Nat.pow_two, ← Nat.pow_mul, ← h2]; exact hf
  have hzp : y ^ ((p - 1) / 2) % p < p := Nat.mod_lt _ (by omega)
  generalize y ^ ((p - 1) / 2) % p = w at hz2 hzp ⊢
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hz2
    · exact h
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hw1
  have hd : p ∣ v * (v + 2) := by
    apply Nat.dvd_of_mod_eq_zero
    have : (1 + v) * (1 + v) = v * (v + 2) + 1 := by grind
    rw [this] at hz2
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    have := Nat.sub_mod_eq_zero_of_mod_eq (show (v * (v + 2) + 1) % p = 1 % p by rw [hz2, h1p])
    simpa using this
  rcases hp.dvd_mul hd with h | h
  · rcases Nat.eq_zero_or_pos v with h0 | h0
    · left; omega
    · exact absurd h (not_dvd_of_pos_of_lt h0 (by omega))
  · right
    have := Nat.le_of_dvd (by omega) h
    obtain ⟨c, hc⟩ := h
    have : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h3 | h3
      · rcases Nat.lt_or_ge c 1 with h4 | h4
        · have : c = 0 := by omega
          subst this; omega
        · omega
      · have : p * c ≥ p * 2 := Nat.mul_le_mul_left p h3
        omega
    subst this; omega

/-- **Step 6**: `κ = g H^{p-1} = y^{(p-1)/2}` with `g = (γ/γ̄)^{(p-1)/2}`, `y = (γ/γ̄) H²` -/
theorem step6_kappa {α : Type} [CommRing α] (a H : α) (h : Nat) : a ^ h * (H ^ 2) ^ h = (a * H ^ 2) ^ h :=
  (mul_pow' a (H ^ 2) h).symm

/-! ## Step 3: the curves -/

/-- the discriminant and `c₄` of `[a₁, a₂, a₃, a₄, a₆]` -/
def discC4 (a : Int × Int × Int × Int × Int) : Int × Int :=
  let (a1, a2, a3, a4, a6) := a
  let b2 := a1 * a1 + 4 * a2
  let b4 := 2 * a4 + a1 * a3
  let b6 := a3 * a3 + 4 * a6
  let b8 := a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
  (-b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6, b2 * b2 - 24 * b4)

/-- **Data**, the table of Step 3: `d`, `E`, `Δ_E`, the CM `j`-invariant, and `r⁴` as a fraction -/
def curves : List (Nat × (Int × Int × Int × Int × Int) × Int × Int × Nat × Nat) :=
  [(1, (0, 0, 0, 1, 0), -64, 1728, 1, 4), (2, (0, 1, 0, -3, 1), 512, 8000, 2, 1),
   (7, (1, -1, 0, -2, -1), -343, -3375, 7, 16), (11, (0, -1, 1, -7, 10), -1331, -32768, 11, 16),
   (19, (0, 0, 1, -38, 90), -6859, -884736, 19, 16), (43, (0, 0, 1, -860, 9707), -79507, -884736000, 43, 16)]

/-- **Step 3**: `Δ_E` and `j = c₄³/Δ` recomputed from the coefficients, so each `E` has CM by `𝒪_K`, and the
`r⁴` of the table satisfy `r^{12} = |Δ_E|/2^{12}`, times `2^6` at `d = 2` -/
theorem step3_table : curves.all (fun x =>
    (discC4 x.2.1).1 == x.2.2.1 && (discC4 x.2.1).2 ^ 3 == x.2.2.2.1 * x.2.2.1 &&
    x.2.2.2.2.1 ^ 3 * 4096 == x.2.2.1.natAbs * x.2.2.2.2.2 ^ 3 * (if x.1 = 2 then 64 else 1)) = true := by
  decide

/-! ## Step 4: Lemma H, the traces -/

/-- **Lemma H**, over `ℚ(i)`: with `π_𝔮 = x + yi`, the traces `±2x`, `±2y` of the elements of norm `p` satisfy
`(2x)² + (2y)² = 4p`, so any two have squares equal up to sign mod `p` -/
theorem lemmaH_traces (x y p : Int) (h : x * x + y * y = p) :
    p ∣ (2 * x) * (2 * x) + (2 * y) * (2 * y) ∧ p ∣ (2 * x) * (2 * x) - (2 * x) * (2 * x) :=
  ⟨⟨4, by grind⟩, ⟨0, by grind⟩⟩

/-! ## The laws -/

variable {α : Type} [CommRing α]

/-- **Hypothesis**, standing for Theorem W: Hida–Tilouine, *Anti-cyclotomic Katz p-adic L-functions and congruence
modules*, Ann. Sci. ÉNS 26 (1993), Theorem II
([numdam](https://www.numdam.org/article/ASENS_1993_4_26_2_189_0.pdf)), with Steps 1–6 of the page, Tate's local
constants and Lemma H. `Y t = ∫ ψ^t dν` for a `𝔇`-valued `ν` and `ψ ≡ 1 (mod p)`, so
`∇^ℓ Y_t = ∫ ψ^t (ψ - 1)^ℓ dν ∈ p^ℓ 𝔇`. -/
structure KatzMeasure (α : Type) [CommRing α] where
  p : α
  Y : Nat → α
  diff : ∀ l t, Dv p l (nab l Y t)

theorem mod_one_of_diff {b : α} {f : Nat → α} (h : ∀ t, Dv b 1 (nabla f t)) (t : Nat) : Dv b 1 (f t - f 0) := by
  induction t with
  | zero => exact ⟨0, by grind⟩
  | succ t ih =>
    have := Dv.add (h t) ih; simp only [nabla] at this
    rwa [show f (t + 1) - f t + (f t - f 0) = f (t + 1) - f 0 by grind] at this

/-- **(148)**: in a class `j = j₀ + (p - 1)t` with `p ∤ E_{j₀} X_{j₀}`, `Z_j = s_t K₁⁻¹ Y_t` with signs `s_t = ±1`
chosen so that `Z_j ≡ Z_{j₀} (mod p)`. Then the signs agree, and `∇^ℓ Z ≡ 0 (mod p^ℓ)` for every `ℓ` -/
theorem law148 (K : KatzMeasure α) {K1inv y0 h : α} (s : Nat → α) (hs : ∀ t, s t = 1 ∨ s t = -1)
    (hK : ∃ k, k * K1inv = 1) (hY0 : y0 * K.Y 0 = 1) (h2 : 2 * h = 1) (hp : ¬ Dv K.p 1 1)
    (hZ : ∀ t, Dv K.p 1 (s t * (K1inv * K.Y t) - s 0 * (K1inv * K.Y 0))) (l t : Nat) :
    Dv K.p l (nab l (fun t => s t * (K1inv * K.Y t)) t) := by
  obtain ⟨k, hk⟩ := hK
  have hsame : ∀ t, s t = s 0 := by
    intro t
    have hY : Dv K.p 1 (K.Y t - K.Y 0) := mod_one_of_diff (fun t => K.diff 1 t) t
    have h1 := Dv.sub (hZ t) (Dv.mul_left (s t * K1inv) hY)
    rw [show s t * (K1inv * K.Y t) - s 0 * (K1inv * K.Y 0) - s t * K1inv * (K.Y t - K.Y 0) =
      (s t - s 0) * (K1inv * K.Y 0) by grind] at h1
    rcases hs t with ht | ht <;> rcases hs 0 with h0 | h0 <;> rw [ht, h0]
    · rw [ht, h0] at h1
      exfalso; apply hp
      have := Dv.mul_left (h * y0 * k) h1
      rwa [show h * y0 * k * ((1 - -1) * (K1inv * K.Y 0)) = (2 * h) * (y0 * K.Y 0) * (k * K1inv) by grind,
        h2, hY0, hk, show (1 : α) * 1 * 1 = 1 by grind] at this
    · rw [ht, h0] at h1
      exfalso; apply hp
      have := Dv.mul_left (-(h * y0 * k)) h1
      rwa [show -(h * y0 * k) * ((-1 - 1) * (K1inv * K.Y 0)) = (2 * h) * (y0 * K.Y 0) * (k * K1inv) by grind,
        h2, hY0, hk, show (1 : α) * 1 * 1 = 1 by grind] at this
  rw [show (fun t => s t * (K1inv * K.Y t)) = fun t => (s 0 * K1inv) * K.Y t from
    funext fun t => by rw [hsame t]; grind, nab_const_mul_apply]
  exact Dv.mul_left _ (K.diff l t)

/-- **(142)**: at `p = 3`, `Y_{t+3} ≡ Y_t (mod 9)`, as `Y_{t+3} - Y_t = ∇³Y_t + 3∇²Y_t + 3∇Y_t`; this is
`ψ³ - 1 = (ψ - 1)(ψ² + ψ + 1) ≡ 0 (mod 9)` -/
theorem law142 (K : KatzMeasure α) (h3 : K.p = 3) (t : Nat) : Dv (3 : α) 2 (K.Y (t + 3) - K.Y t) := by
  have e : K.Y (t + 3) - K.Y t = nab 3 K.Y t + 3 * nab 2 K.Y t + 3 * nab 1 K.Y t := by
    simp only [nab, nabla]; grind
  have d3 := K.diff 3 t; have d2 := K.diff 2 t; have d1 := K.diff 1 t
  rw [h3] at d3 d2 d1
  rw [e]
  refine Dv.add (Dv.add (Dv.mono (by omega) d3) ?_) ?_
  · have := Dv.mul (Dv.pow_self (b := (3 : α)) 1) d2; rw [Semiring.pow_one] at this; exact Dv.mono (by omega) this
  · have := Dv.mul (Dv.pow_self (b := (3 : α)) 1) d1; rw [Semiring.pow_one] at this; exact this

/-- **(142)**: `u ≡ 1 (mod 3)` gives `u³ ≡ 1 (mod 9)`, for `u₁` and for `ψ` -/
theorem cube_mod_nine (x : α) : Dv (3 : α) 2 ((1 + 3 * x) ^ 3 - 1) :=
  ⟨x + 3 * x * x + 3 * x * x * x, by
    rw [show (3 : Nat) = 2 + 1 from rfl, Semiring.pow_succ, Semiring.pow_two, Semiring.pow_two]; grind⟩

/-- **(142)**: `[a_𝔮²] = 1` at `p = 3`, as `a² ≡ 1 (mod 3)` for `3 ∤ a` -/
theorem sq_mod_three (a : Int) (h : a % 3 ≠ 0) : (a * a) % 3 = 1 := by
  obtain ⟨q, r, rfl, h0, h8⟩ : ∃ q r, a = 3 * q + r ∧ 0 ≤ r ∧ r < 3 := ⟨a / 3, a % 3, by omega, by omega, by omega⟩
  have e : (3 * q + r) * (3 * q + r) = 3 * (3 * q * q + 2 * r * q) + r * r := by grind
  have : r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl <;> omega

/-- **(138)**, the step from Theorem W at `t = 0, 1`: with `Y_0 = σ_0 K₁ E_j X_j` and
`Y_1 = σ_1 ε K₁ [a_𝔮²]^{-1} E_{j+p-1} X_{j+p-1}`, `Y_1 ≡ Y_0` gives
`E_{j+p-1} X_{j+p-1} ≡ ±[a_𝔮²] E_j X_j (mod p)`; `s1` stands for `σ_1 ε` -/
theorem law138_step (K : KatzMeasure α) {F0 F1 K1 k1 T Tinv s0 s1 : α} (hY0 : K.Y 0 = s0 * K1 * F0)
    (hY1 : K.Y 1 = s1 * K1 * Tinv * F1) (hk : k1 * K1 = 1) (hT : T * Tinv = 1) (hs1 : s1 * s1 = 1) :
    Dv K.p 1 (F1 - s1 * s0 * T * F0) := by
  have h := Dv.mul_left (s1 * T * k1) (K.diff 1 0)
  simp only [nab, nabla, Nat.zero_add] at h
  rw [hY0, hY1, show s1 * T * k1 * (s1 * K1 * Tinv * F1 - s0 * K1 * F0) =
    (s1 * s1) * (T * Tinv) * (k1 * K1) * F1 - s1 * s0 * T * F0 * (k1 * K1) by grind, hs1, hT, hk,
    show (1 : α) * 1 * 1 * F1 - s1 * s0 * T * F0 * 1 = F1 - s1 * s0 * T * F0 by grind] at h
  exact h

/-- **(138)**, `E_m ≡ 1 (mod p)` at `m ≥ 1`: each factor is `1 - α^m/ᾱ^{m+1}` with `v(α) ≥ 1` -/
theorem euler_factor_one {p a w : α} (ha : Dv p 1 a) {m : Nat} (hm : 1 ≤ m) : Dv p 1 ((1 - a ^ m * w) - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show (1 - a ^ (1 + n) * w) - 1 = -(a * (a ^ n * w)) by rw [Nat.add_comm, Semiring.pow_succ]; grind]
  exact (Dv.mul_right _ ha).neg

/-- **(138)** at `j = 0`: the factor `1 - 1/ᾱ` of `E_0` at `𝔮` is `≡ -N_𝔮/a_𝔮`, as
`(ᾱ - 1) a_𝔮 + N_𝔮 ᾱ = α (ᾱ - 1)(1 + ᾱ)` with `a_𝔮 = α + ᾱ`, `N_𝔮 = (1 - α)(1 - ᾱ)` and `v(α) ≥ 1` -/
theorem e0_factor_split {p a ab : α} (ha : Dv p 1 a) :
    Dv p 1 ((ab - 1) * (a + ab) + (1 - a) * (1 - ab) * ab) := by
  rw [show (ab - 1) * (a + ab) + (1 - a) * (1 - ab) * ab = a * ((ab - 1) * (1 + ab)) by grind]
  exact Dv.mul_right _ ha

/-- **(139)** at `a = 1`: where `p ∣ N_𝔮 = (1 - α)(1 - ᾱ)`, `ᾱ ≡ 1 (mod p)`, as `a_𝔮 = α + ᾱ` is a unit. So the
factor `1 - 1/ᾱ = (ᾱ - 1)/ᾱ` of `E_0` vanishes mod `p` -/
theorem e0_factor_zero {p a ab ai : α} (ha : Dv p 1 a) (hN : Dv p 1 ((1 - a) * (1 - ab)))
    (hai : ai * (a + ab) = 1) : Dv p 1 (ab - 1) := by
  have h := Dv.sub (e0_factor_split (ab := ab) ha) (Dv.mul_right ab hN)
  rw [show (ab - 1) * (a + ab) + (1 - a) * (1 - ab) * ab - (1 - a) * (1 - ab) * ab = (ab - 1) * (a + ab) by grind]
    at h
  have h' := Dv.mul_left ai h
  rwa [show ai * ((ab - 1) * (a + ab)) = (ai * (a + ab)) * (ab - 1) by grind, hai,
    show (1 : α) * (ab - 1) = ab - 1 by grind] at h'

/-- **(139)** at `a = 1`: with `E_0 = (ᾱ - 1) w` by `e0_factor_zero`, the step of (138) at `j = 0` gives
`E_{p-1} X_{p-1} ≡ 0 (mod p)`, and `E_{p-1} ≡ 1` (`euler_factor_one`) is a unit, so `X_{p-1} ≡ 0 (mod p)`.
`X0` lies in `α` by Lemma I. At `a = 0` (139) is the integrality of `X_{p-1}`. -/
theorem law139_one (K : KatzMeasure α) {E0 X0 E1 X1 K1 k1 T Tinv s0 s1 e1 ab w : α}
    (hY0 : K.Y 0 = s0 * K1 * (E0 * X0)) (hY1 : K.Y 1 = s1 * K1 * Tinv * (E1 * X1)) (hk : k1 * K1 = 1)
    (hT : T * Tinv = 1) (hs1 : s1 * s1 = 1) (hab : Dv K.p 1 (ab - 1)) (hE0 : E0 = (ab - 1) * w)
    (he1 : e1 * E1 = 1) : Dv K.p 1 X1 := by
  have h := law138_step K hY0 hY1 hk hT hs1
  have h2 : Dv K.p 1 (s1 * s0 * T * (E0 * X0)) := by
    rw [hE0, show s1 * s0 * T * ((ab - 1) * w * X0) = (ab - 1) * (s1 * s0 * T * w * X0) by grind]
    exact Dv.mul_right _ hab
  have h3 := Dv.mul_left e1 (Dv.add h h2)
  rwa [show e1 * (E1 * X1 - s1 * s0 * T * (E0 * X0) + s1 * s0 * T * (E0 * X0)) = (e1 * E1) * X1 by grind, he1,
    show (1 : α) * X1 = X1 by grind] at h3

/-- **Data**, the counterexample to (138) with `E_j = 1`, from heegner49.py's values at `(p, d) = (7, 19)`, `j = 1`,
`𝔫` over 11, as constants.py prints them: `(X₁, X₇)` at `u = 1, 2, 2√-19, -1`. `a_𝔮 = ±3`, `a_𝔮² ≡ 2 (mod 7)` -/
def counter138 : List (Int × Int) :=
  [(18, 11397821952), (2096, 651107107040133120), (5472, 21840508451539052396544), (64, 8651536289759232)]

/-- **(138)** with `E_j = 1` fails: `X₇ ≢ ±X₁`, while `X₇ ≡ ±a_𝔮² X₁ (mod 7)`. At `u = 1` the sign is `-`:
`X₇ ≡ -2 ⋅ 18`, where the page prints `2 ⋅ 18` -/
theorem counter138_check : counter138.all (fun x =>
    (x.2 - x.1) % 7 != 0 && (x.2 + x.1) % 7 != 0 && ((x.2 - 9 * x.1) % 7 == 0 || (x.2 + 9 * x.1) % 7 == 0)) = true ∧
    (11397821952 + 2 * 18 : Int) % 7 = 0 ∧ (11397821952 - 2 * 18 : Int) % 7 ≠ 0 ∧ (9 : Int) % 7 = 2 := by decide

/-! ## (48) and (49) at split `p` -/

/-- **(48)**, `λ_A/λ_B`: on `(β)`, `(β/β̄)^{(p-1)/2} (ββ̄/p)` has avatar `≡ 1` at every Frobenius. With Euler's
criterion `(x/p) ≡ x^{(p-1)/2}`, this is `b^h (bc)^h ≡ c^h (mod p)` for `p`-units `b = i_p(β)`, `c = i_p(β̄)` -/
theorem avatar_AB {p b c : Nat} (hp : IsPrime p) (hb : ¬ p ∣ b) (hodd : p % 2 = 1) :
    (b ^ ((p - 1) / 2) * (b * c) ^ ((p - 1) / 2)) % p = c ^ ((p - 1) / 2) % p := by
  rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add, show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega,
    Nat.mul_mod, fermat hp hb, Nat.one_mul, Nat.mod_mod]

/-- **(48)**, the local factor at `𝔓 = 𝔮̄`, with Tate's (3.2.6.2) as the hypothesis
`ε = λ_{B,𝔓}(p) (-1/p) g_p`, `λ_{B,𝔓}(p) = ψ(𝔮̄)^{2j+1} p^{-(j+1)}`, and `g_p² = (-1/p) p`: then
`ε ⋅ p^j ψ(𝔮̄)^{-(2j+1)} (c_p/p) g_p = (c_p/p) = λ_{B,𝔓}(2ϑ)` -/
theorem local_factor (L Linv pp pinv s g cp eps : α) (j : Nat) (hL : L * Linv = 1) (hp : pp * pinv = 1)
    (hs : s * s = 1) (hg : g * g = s * pp)
    (hTate : eps = L * pinv ^ (j + 1) * s * g) :
    eps * (pp ^ j * Linv * cp * g) = cp := by
  subst hTate
  have e : pinv ^ (j + 1) * pp ^ j * pp = 1 := by
    rw [Semiring.pow_succ, show pinv ^ j * pinv * pp ^ j * pp = (pinv * pp) ^ j * (pinv * pp) by
      rw [mul_pow']; grind, show pinv * pp = 1 by grind]
    rw [show (1 : α) ^ j = 1 by
      induction j with
      | zero => rw [Semiring.pow_zero]
      | succ j ih => rw [Semiring.pow_succ, ih]; grind]
    grind
  grind

/-- **(48)**, the periods: `i^{p-1} = (i²)^{(p-1)/2} = (-1)^{(p-1)/2} = (-1/p)` -/
theorem i_pow (i : α) (hi : i * i = -1) (p : Nat) (hp : p % 2 = 1) : i ^ (p - 1) = (-1) ^ ((p - 1) / 2) := by
  rw [show p - 1 = 2 * ((p - 1) / 2) by omega]
  rw [show 2 * ((p - 1) / 2) / 2 = (p - 1) / 2 by omega]
  generalize (p - 1) / 2 = h
  induction h with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]
  | succ h ih => rw [show 2 * (h + 1) = 2 * h + 2 by omega, Semiring.pow_add, ih, Semiring.pow_two, hi,
      Semiring.pow_succ]

theorem Dv.pow_sub {b x y : α} (h : Dv b 1 (x - y)) : ∀ n : Nat, Dv b 1 (x ^ n - y ^ n)
  | 0 => ⟨0, by rw [Semiring.pow_zero, Semiring.pow_zero]; grind⟩
  | n + 1 => by
    rw [Semiring.pow_succ, Semiring.pow_succ,
      show x ^ n * x - y ^ n * y = x ^ n * (x - y) + (x ^ n - y ^ n) * y by grind]
    exact Dv.add (Dv.mul_left _ h) (Dv.mul_right _ (Dv.pow_sub h n))

/-- **(48)**, the assembly: from the congruence that (4.13) of Betina–Hsieh gives at `λ_A` and `λ_B`, with
`i_p(ψ(𝔮̄)) ≡ a_p` and `Ω_p^{p-1} ≡ a_p^{-1}` (Lemma H), `V(k + j) ≡ P a_p^{-2j} W_j` with
`P = (Ω_∞/Ω_j)^{p-1} B` and `B = Im(ϑ)^{(p-1)/2} (c_p/p) g_p/√p` -/
theorem assembly48 {b : α} (Om Ih Iinv Rj Rinv EA V W psi psiInv a ainv cp gq : α) (j : Nat)
    (hdisp : Dv b 1 (Om * Iinv * Rj * EA * V - psiInv ^ (2 * j + 1) * cp * gq * W))
    (hOm : Dv b 1 (Om - ainv)) (ha : a * ainv = 1) (hpsi : Dv b 1 (psi - a)) (hpsiInv : psi * psiInv = 1)
    (hEA : Dv b 1 (EA - 1)) (hI : Ih * Iinv = 1) (hR : Rinv * Rj = 1) :
    Dv b 1 (V - Rinv * (Ih * cp * gq) * ainv ^ (2 * j) * W) := by
  -- `ψ⁻¹ ≡ a⁻¹`
  have hinv : Dv b 1 (psiInv - ainv) := by
    have := Dv.mul_left (-(psiInv * ainv)) hpsi
    rwa [show -(psiInv * ainv) * (psi - a) = psiInv - ainv by grind] at this
  have hpow := Dv.pow_sub hinv (2 * j + 1)
  -- multiply the display by `a Ih Rinv`
  have h1 := Dv.mul_left (a * Ih * Rinv) hdisp
  -- replace `Ω_p^{p-1}` by `a⁻¹`, `E_A` by 1, `ψ⁻¹` by `a⁻¹`
  have h2 := Dv.mul_left (a * Ih * Rinv * Iinv * Rj * EA * V) hOm
  have h3 := Dv.mul_left (Ih * Rinv * Iinv * Rj * V) hEA
  have h4 := Dv.mul_left (a * Ih * Rinv * cp * gq * W) hpow
  have := Dv.add (Dv.sub (Dv.sub h1 h2) h3) h4
  rw [show (2 * j + 1) = 2 * j + 1 from rfl, Semiring.pow_succ ainv (2 * j)] at this
  rw [show a * Ih * Rinv * (Om * Iinv * Rj * EA * V - psiInv ^ (2 * j + 1) * cp * gq * W) -
      a * Ih * Rinv * Iinv * Rj * EA * V * (Om - ainv) - Ih * Rinv * Iinv * Rj * V * (EA - 1) +
      a * Ih * Rinv * cp * gq * W * (psiInv ^ (2 * j + 1) - ainv ^ (2 * j) * ainv) =
    (a * ainv) * (Ih * Iinv) * (Rinv * Rj) * EA * V - (Ih * Iinv) * (Rinv * Rj) * V * (EA - 1) -
      (a * ainv) * Rinv * (Ih * cp * gq) * ainv ^ (2 * j) * W by grind, ha, hI, hR] at this
  rwa [show 1 * 1 * 1 * EA * V - 1 * 1 * V * (EA - 1) - 1 * Rinv * (Ih * cp * gq) * ainv ^ (2 * j) * W =
    V - Rinv * (Ih * cp * gq) * ainv ^ (2 * j) * W by grind] at this

/-- `(2/p)` by the second supplementary law, `1` at `p ≡ ±1 (mod 8)` and `-1` at `p ≡ ±3` -/
def chi2 (p : Nat) : Int := if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1

theorem neg_one_pow_mod (n : Nat) : (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, ih]
    by_cases h : n % 2 = 0
    · simp only [h, show ¬ ((n + 1) % 2 = 0) from by omega, ↓reduceIte]; rfl
    · simp only [h, show (n + 1) % 2 = 0 from by omega, ↓reduceIte]; rfl

/-- **The sign**, `p ≡ 1 (mod 4)`: `(i_p(i)/p) = (-1)^{(p-1)/4} = (2/p)` -/
theorem sign_one_mod_four (p : Nat) (h : p % 4 = 1) : (-1 : Int) ^ ((p - 1) / 4) = chi2 p := by
  rw [neg_one_pow_mod]; simp only [chi2]
  have : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases this with h8 | h8
  · simp only [show (p - 1) / 4 % 2 = 0 from by omega, show p % 8 = 1 ∨ p % 8 = 7 from by omega, ↓reduceIte]
  · simp only [show ¬ ((p - 1) / 4 % 2 = 0) from by omega, show ¬ (p % 8 = 1 ∨ p % 8 = 7) from by omega,
      ↓reduceIte]

/-- **The sign**, `p ≡ 3 (mod 4)`: `(2/p)(-1)^{(p-3)/4} = -1` at `p ≡ 3` and at `p ≡ 7 (mod 8)` -/
theorem sign_three_mod_four (p : Nat) (h : p % 4 = 3) : chi2 p * (-1 : Int) ^ ((p - 3) / 4) = -1 := by
  rw [neg_one_pow_mod]; simp only [chi2]
  have : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases this with h8 | h8
  · simp only [show (p - 3) / 4 % 2 = 0 from by omega, show ¬ (p % 8 = 1 ∨ p % 8 = 7) from by omega,
      ↓reduceIte]; rfl
  · simp only [show ¬ ((p - 3) / 4 % 2 = 0) from by omega, show p % 8 = 1 ∨ p % 8 = 7 from by omega,
      ↓reduceIte]; rfl

theorem one_pow' (n : Nat) : (1 : α) ^ n = 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ, ih]; grind

/-- the common part of `B`: with Euler's criterion `c_p^h ≡ (c_p/p)` and `2^h ≡ (2/p)`, `h = (p-1)/2`, as
hypotheses, `c_p^h 2^{-h} (c_p/p) ≡ (2/p)`; `B_one_mod_four_proved` of `PAdicClassical.lean` proves both criteria -/
theorem B_core {b : α} (cp lc l2 h2 : α) (h : Nat) (hlc : lc * lc = 1) (hl2 : l2 * l2 = 1) (h2inv : 2 * h2 = 1)
    (hEc : Dv b 1 (cp ^ h - lc)) (hE2 : Dv b 1 (2 ^ h - l2)) :
    Dv b 1 (cp ^ h * h2 ^ h * lc - l2) := by
  have hh2 : Dv b 1 (h2 ^ h - l2) := by
    have e : 2 ^ h * h2 ^ h = (1 : α) := by rw [← mul_pow', h2inv, one_pow']
    have := Dv.mul_left (-(l2 * h2 ^ h)) hE2
    rwa [show -(l2 * h2 ^ h) * (2 ^ h - l2) = h2 ^ h * (l2 * l2) - l2 * (2 ^ h * h2 ^ h) by grind, hl2, e,
      show h2 ^ h * 1 - l2 * 1 = h2 ^ h - l2 by grind] at this
  have := Dv.add (Dv.mul_left (h2 ^ h * lc) hEc) (Dv.mul_left (lc * lc) hh2)
  rwa [show h2 ^ h * lc * (cp ^ h - lc) + lc * lc * (h2 ^ h - l2) = cp ^ h * h2 ^ h * lc - (lc * lc) * l2 by grind,
    hlc, show cp ^ h * h2 ^ h * lc - 1 * l2 = cp ^ h * h2 ^ h * lc - l2 by grind] at this

theorem neg_i_sq_pow (i : α) (hi : i * i = -1) (m : Nat) : (-i) ^ (2 * m) = (-1) ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by omega, Semiring.pow_add, ih, Semiring.pow_succ (-1 : α),
      Semiring.pow_two]; grind

/-- **The sign**, `B ≡ (-1/p) = 1` at `p ≡ 1 (mod 4)`: `g_p = √p` (Gauss) and `√|D_K| = -i c_p`, so
`B = (-i c_p/2)^{(p-1)/2} (c_p/p)`, and `(-i)^{(p-1)/2} = (-1)^{(p-1)/4} = (2/p)` (`sign_one_mod_four`) -/
theorem B_one_mod_four {b : α} (i cp lc l2 h2 : α) (p : Nat) (hp4 : p % 4 = 1) (hi : i * i = -1)
    (hlc : lc * lc = 1) (hl2 : l2 * l2 = 1) (h2inv : 2 * h2 = 1)
    (hEc : Dv b 1 (cp ^ ((p - 1) / 2) - lc)) (hE2 : Dv b 1 (2 ^ ((p - 1) / 2) - l2))
    (hchi2 : (-1 : α) ^ ((p - 1) / 4) = l2) :
    Dv b 1 ((-i * cp * h2) ^ ((p - 1) / 2) * lc - 1) := by
  have hmi : (-i) ^ ((p - 1) / 2) = l2 := by
    rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) by omega, neg_i_sq_pow i hi, hchi2]
  have := Dv.mul_left l2 (B_core cp lc l2 h2 _ hlc hl2 h2inv hEc hE2)
  rw [mul_pow', mul_pow', hmi]
  rwa [show l2 * (cp ^ ((p - 1) / 2) * h2 ^ ((p - 1) / 2) * lc - l2) =
    l2 * cp ^ ((p - 1) / 2) * h2 ^ ((p - 1) / 2) * lc - l2 * l2 by grind, hl2] at this

/-- **The sign**, `B ≡ (-1/p) = -1` at `p ≡ 3 (mod 4)`: `g_p = i√p` (Gauss) and `√|D_K| = -i c_p`, so
`B = (-i c_p/2)^{(p-1)/2} (c_p/p)\, i`, and `(-i)^{(p-1)/2} i = (-1)^{(p-3)/4}`, with
`(2/p)(-1)^{(p-3)/4} = -1` (`sign_three_mod_four`) -/
theorem B_three_mod_four {b : α} (i cp lc l2 h2 : α) (p : Nat) (hp4 : p % 4 = 3) (hi : i * i = -1)
    (hlc : lc * lc = 1) (hl2 : l2 * l2 = 1) (h2inv : 2 * h2 = 1)
    (hEc : Dv b 1 (cp ^ ((p - 1) / 2) - lc)) (hE2 : Dv b 1 (2 ^ ((p - 1) / 2) - l2))
    (hchi2 : l2 * (-1 : α) ^ ((p - 3) / 4) = -1) :
    Dv b 1 ((-i * cp * h2) ^ ((p - 1) / 2) * lc * i - (-1)) := by
  have hmi : (-i) ^ ((p - 1) / 2) * i = (-1) ^ ((p - 3) / 4) := by
    rw [show (p - 1) / 2 = 2 * ((p - 3) / 4) + 1 by omega, Semiring.pow_succ, neg_i_sq_pow i hi]; grind
  have := Dv.mul_left ((-1 : α) ^ ((p - 3) / 4)) (B_core cp lc l2 h2 _ hlc hl2 h2inv hEc hE2)
  rw [mul_pow', mul_pow']
  rwa [show (-1 : α) ^ ((p - 3) / 4) * (cp ^ ((p - 1) / 2) * h2 ^ ((p - 1) / 2) * lc - l2) =
    (-i) ^ ((p - 1) / 2) * i * cp ^ ((p - 1) / 2) * h2 ^ ((p - 1) / 2) * lc - l2 * (-1) ^ ((p - 3) / 4) by
      rw [← hmi]; grind, hchi2,
    show (-i) ^ ((p - 1) / 2) * i * cp ^ ((p - 1) / 2) * h2 ^ ((p - 1) / 2) * lc - -1 =
      (-i) ^ ((p - 1) / 2) * cp ^ ((p - 1) / 2) * h2 ^ ((p - 1) / 2) * lc * i - -1 by grind] at this

/-- **The sign**, the last step: with `h = (p-1)/2`, `(-1/p) = (-1)^h`, `(Ω_∞/Ω_j)^{p-1} ≡ (-1/p)^e` where
`e = [Ω_j = Ω^-] = [j + h odd]`, and `B ≡ (-1/p)`, `P ≡ (-1)^{he + h} = (-1)^{hj} = (-1/p)^j` -/
theorem sign_P (p j : Nat) :
    (-1 : Int) ^ ((p - 1) / 2 * (if (j + (p - 1) / 2) % 2 = 1 then 1 else 0) + (p - 1) / 2) =
      (-1 : Int) ^ ((p - 1) / 2 * j) := by
  rw [neg_one_pow_mod, neg_one_pow_mod]
  generalize (p - 1) / 2 = h
  have key : (h * (if (j + h) % 2 = 1 then 1 else 0) + h) % 2 = (h * j) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod h j]
    have hh := Nat.mod_two_eq_zero_or_one h
    have hj := Nat.mod_two_eq_zero_or_one j
    split <;> rcases hh with hh | hh <;> rcases hj with hj | hj <;> simp only [hh, hj] <;> omega
  rw [key]

end ThetaLaws.Weights.PAdic
