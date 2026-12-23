import ThetaLaws.Ternary.InertBaseClass
import ThetaLaws.Congruent.GIRing
import ThetaLaws.Congruent.QSymModel

/-!
# Valuations at a Gaussian prime, on `ℚ(i)^×`

`proofs/inert-base-3.md`, the primes `𝔓₁, 𝔓₁'` over `w_b` and `𝔓₂, 𝔓₂'` over `w_a` of Proposition 7, for `F = ℚ(i)`.

* `PrimeEl π`: `π ∈ ℤ[i]` is nonzero, of norm at least 2, and prime (`π ∣ xy` gives `π ∣ x` or `π ∣ y`).
* `vG π z`: the largest `k` with `π^k ∣ z`, for `z ≠ 0`. `vG_mul`: `vG π (z w) = vG π z + vG π w` for `z, w ≠ 0`, since
  `z = π^a z₀` and `w = π^b w₀` with `π ∤ z₀ w₀`, and `ℤ[i]` has no zero divisors.
* `vF π x`: the valuation of `x ∈ ℚ(i)^×` as pairs of rationals, `x = z / D` with `z ∈ ℤ[i]`, `D ∈ ℤ`: `vG π z - vG π D`,
  independent of the representation (`vF_rep`). `vF_mul`: `vF π (x y) = vF π x + vF π y`; `vF_conj`: `vF π̄ (x̄) = vF π x`.
* `parF π x`: the parity bit of `vF π x`, additive: `parF_mul`.

See `docs/lean-ternary-2.md`.
-/

namespace ThetaLaws.Ternary.InertBaseVal

open ThetaLaws.Congruent GI Lean.Grind

/-- `π^k ∣ z` in `ℤ[i]` -/
def Dk (π : GI) (k : Nat) (z : GI) : Prop := ∃ γ, z = π ^ k * γ

structure PrimeEl (π : GI) : Prop where
  ne : π ≠ 0
  two_le : 2 ≤ π.norm
  prime : ∀ x y : GI, Dk π 1 (x * y) → Dk π 1 x ∨ Dk π 1 y

section Val

variable {π : GI}

theorem pow_one' (x : GI) : x ^ 1 = x := by
  rw [Semiring.pow_succ, Semiring.pow_zero]; grind

theorem pow_add' (x : GI) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, ih]; grind

theorem dk_zero (z : GI) : Dk π 0 z := ⟨z, by simp only [Semiring.pow_zero]; grind⟩

theorem dk_pred {k : Nat} {z : GI} (h : Dk π (k + 1) z) : Dk π k z := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨π * γ, by rw [hγ, Semiring.pow_succ]; grind⟩

theorem dk_le {a b : Nat} {z : GI} (hab : a ≤ b) (h : Dk π b z) : Dk π a z := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact h
  | succ b ih =>
    by_cases hh : a = b + 1
    · rw [hh]; exact h
    · exact ih (by omega) (dk_pred h)

theorem pow_ne_zero (h : PrimeEl π) : ∀ k : Nat, π ^ k ≠ 0
  | 0 => by simp only [Semiring.pow_zero]; intro h0; have := congrArg GI.re h0; simp at this
  | k + 1 => by
    rw [Semiring.pow_succ]
    intro h0
    rcases eq_zero_of_mul h0 with h1 | h1
    · exact pow_ne_zero h k h1
    · exact h.ne h1

theorem norm_pow (π : GI) : ∀ k : Nat, (π ^ k).norm = π.norm ^ k
  | 0 => by simp only [Semiring.pow_zero]; decide
  | k + 1 => by rw [Semiring.pow_succ, norm_mul, norm_pow π k, Int.pow_succ]

theorem norm_pos {z : GI} (hz : z ≠ 0) : 1 ≤ z.norm := by
  have h0 : 0 ≤ z.norm := z.norm_nonneg
  exact Classical.byContradiction fun hc => hz (eq_zero_of_norm (by omega))

theorem pow_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (pow_mono ha hab k) hab ha (Int.le_trans (Int.pow_nonneg ha) (pow_mono ha hab k))

theorem dk_bound (h : PrimeEl π) {k : Nat} {z : GI} (hz : z ≠ 0) (hk : Dk π k z) : k < z.norm.natAbs + 1 := by
  obtain ⟨γ, hγ⟩ := hk
  have hγ0 : γ ≠ 0 := fun h0 => hz (by rw [hγ, h0]; apply ext' <;> simp [mul_re, mul_im])
  have h1 := norm_pos hγ0
  have h2 : z.norm = π.norm ^ k * γ.norm := by rw [hγ, norm_mul, norm_pow]
  have h3 : (2 : Int) ^ k ≤ π.norm ^ k := pow_mono (by omega) h.two_le k
  have h4 : π.norm ^ k ≤ z.norm := by
    rw [h2]
    have : 0 ≤ π.norm ^ k := Int.pow_nonneg (by have := h.two_le; omega)
    have := Int.mul_le_mul_of_nonneg_left h1 this
    rwa [Int.mul_one] at this
  have h5 : k < 2 ^ k := Nat.lt_two_pow_self
  have h6 : (k : Int) < 2 ^ k := by exact_mod_cast h5
  have h7 : 0 ≤ z.norm := z.norm_nonneg
  omega

theorem exists_exact (h : PrimeEl π) {z : GI} (hz : z ≠ 0) : ∃ a, Dk π a z ∧ ¬ Dk π (a + 1) z := by
  have hex : ∃ K, ¬ Dk π K z := ⟨z.norm.natAbs + 1, fun hk => by have := dk_bound h hz hk; omega⟩
  obtain ⟨K, hK⟩ := hex
  have : ∀ K, ¬ Dk π K z → ∃ a, Dk π a z ∧ ¬ Dk π (a + 1) z := by
    intro K
    induction K with
    | zero => intro h0; exact absurd (dk_zero z) h0
    | succ K ih =>
      intro hK
      by_cases hd : Dk π K z
      · exact ⟨K, hd, hK⟩
      · exact ih hd
  exact this K hK

open Classical in
noncomputable def vG (π z : GI) : Nat :=
  if h : ∃ a, Dk π a z ∧ ¬ Dk π (a + 1) z then Classical.choose h else 0

theorem vG_spec (h : PrimeEl π) {z : GI} (hz : z ≠ 0) : Dk π (vG π z) z ∧ ¬ Dk π (vG π z + 1) z := by
  classical
  have hex := exists_exact h hz
  unfold vG
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem vG_unique (h : PrimeEl π) {z : GI} (hz : z ≠ 0) {a : Nat} (h1 : Dk π a z) (h2 : ¬ Dk π (a + 1) z) :
    vG π z = a := by
  obtain ⟨s1, s2⟩ := vG_spec h hz
  rcases Nat.lt_trichotomy (vG π z) a with hlt | heq | hgt
  · exact absurd (dk_le (by omega) h1) s2
  · exact heq
  · exact absurd (dk_le (by omega) s1) h2

theorem dk_split {a : Nat} {z : GI} (h1 : Dk π a z) (h2 : ¬ Dk π (a + 1) z) : ∃ z0, z = π ^ a * z0 ∧ ¬ Dk π 1 z0 := by
  obtain ⟨γ, hγ⟩ := h1
  refine ⟨γ, hγ, fun ⟨δ, hδ⟩ => h2 ⟨δ, ?_⟩⟩
  rw [hγ, hδ, pow_one', Semiring.pow_succ]; grind

theorem vG_mul (h : PrimeEl π) {z w : GI} (hz : z ≠ 0) (hw : w ≠ 0) : vG π (z * w) = vG π z + vG π w := by
  have hzw : z * w ≠ 0 := fun h0 => by rcases eq_zero_of_mul h0 with h1 | h1 <;> contradiction
  obtain ⟨a1, a2⟩ := vG_spec h hz
  obtain ⟨b1, b2⟩ := vG_spec h hw
  obtain ⟨z0, hz0, hz1⟩ := dk_split a1 a2
  obtain ⟨w0, hw0, hw1⟩ := dk_split b1 b2
  apply vG_unique h hzw
  · refine ⟨z0 * w0, ?_⟩
    rw [hz0, hw0, pow_add']; grind
  · rintro ⟨t, ht⟩
    have e : π ^ (vG π z + vG π w) * (z0 * w0 - π * t) = 0 := by
      have : z * w = π ^ (vG π z + vG π w) * (z0 * w0) := by rw [hz0, hw0, pow_add']; grind
      rw [this] at ht
      rw [Semiring.pow_succ] at ht
      grind
    rcases eq_zero_of_mul e with h1 | h1
    · exact pow_ne_zero h _ h1
    · apply (h.prime z0 w0 ⟨t, ?_⟩).elim hz1 hw1
      rw [pow_one']; grind

end Val

/-! ## `ℚ(i)^×` -/

section Frac

open ThetaLaws.Ternary.InertBaseHilb

theorem rat_rep (q : Rat) : q * ((q.den : Int) : Rat) = (q.num : Rat) := by
  have h : (q.num : Rat) / ((q.den : Int) : Rat) = q := by
    rw [← Rat.divInt_eq_div]; exact Rat.num_divInt_den q
  have hd : ((q.den : Int) : Rat) ≠ 0 := by
    intro h0
    have h1 : ((q.den : Int)) = 0 := by exact_mod_cast h0
    have := q.den_pos; omega
  have h2 := Rat.div_mul_cancel (a := (q.num : Rat)) hd
  rw [h] at h2
  exact h2

theorem rat_rep' (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have := rat_rep q
  exact_mod_cast this

/-- `x = z / D` for `z ∈ ℤ[i]` and `D ∈ ℤ` -/
def IsRep (x : Rat × Rat) (z : GI) (D : Int) : Prop :=
  D ≠ 0 ∧ x.1 * (D : Rat) = (z.re : Rat) ∧ x.2 * (D : Rat) = (z.im : Rat)

theorem exists_rep (x : Rat × Rat) : ∃ (z : GI) (D : Int), IsRep x z D := by
  refine ⟨⟨x.1.num * x.2.den, x.2.num * x.1.den⟩, (x.1.den : Int) * (x.2.den : Int), ?_, ?_, ?_⟩
  · have h1 := x.1.den_pos; have h2 := x.2.den_pos
    exact Int.mul_ne_zero (by omega) (by omega)
  · have h := rat_rep' x.1
    show x.1 * (((x.1.den : Int) * (x.2.den : Int) : Int) : Rat) = ((x.1.num * x.2.den : Int) : Rat)
    push_cast
    grind
  · have h := rat_rep' x.2
    show x.2 * (((x.1.den : Int) * (x.2.den : Int) : Int) : Rat) = ((x.2.num * x.1.den : Int) : Rat)
    push_cast
    grind

theorem rep_ne {x : Rat × Rat} {z : GI} {D : Int} (h : IsRep x z D) (hx : x ≠ (0, 0)) : z ≠ 0 := by
  intro h0
  obtain ⟨hD, h1, h2⟩ := h
  have hD' : (D : Rat) ≠ 0 := by intro e; apply hD; exact_mod_cast e
  rw [h0] at h1 h2
  simp only [zero_re, zero_im] at h1 h2
  have a1 : x.1 = 0 := by
    rcases Rat.mul_eq_zero.1 (by simpa using h1) with e | e
    · exact e
    · exact absurd e hD'
  have a2 : x.2 = 0 := by
    rcases Rat.mul_eq_zero.1 (by simpa using h2) with e | e
    · exact e
    · exact absurd e hD'
  exact hx (Prod.ext a1 a2)

theorem ofInt_ne {D : Int} (hD : D ≠ 0) : ofInt D ≠ 0 := fun h => hD (by have := congrArg GI.re h; simpa [ofInt] using this)

theorem ofInt_mul' (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply ext' <;> simp [ofInt, mul_re, mul_im]

theorem rep_cross {x : Rat × Rat} {z z' : GI} {D D' : Int} (h : IsRep x z D) (h' : IsRep x z' D') :
    z * ofInt D' = z' * ofInt D := by
  obtain ⟨_, h1, h2⟩ := h
  obtain ⟨_, h1', h2'⟩ := h'
  apply ext'
  · simp only [mul_re, ofInt]
    have : (z.re : Rat) * (D' : Rat) = (z'.re : Rat) * (D : Rat) := by rw [← h1, ← h1']; grind
    have : z.re * D' = z'.re * D := by exact_mod_cast this
    grind
  · simp only [mul_im, ofInt]
    have : (z.im : Rat) * (D' : Rat) = (z'.im : Rat) * (D : Rat) := by rw [← h2, ← h2']; grind
    have : z.im * D' = z'.im * D := by exact_mod_cast this
    grind

variable {π : GI}

theorem rep_val (hπ : PrimeEl π) {x : Rat × Rat} {z z' : GI} {D D' : Int} (h : IsRep x z D) (h' : IsRep x z' D')
    (hx : x ≠ (0, 0)) : (vG π z : Int) - vG π (ofInt D) = (vG π z' : Int) - vG π (ofInt D') := by
  have e := rep_cross h h'
  have hz := rep_ne h hx
  have hz' := rep_ne h' hx
  have hD := ofInt_ne h.1
  have hD' := ofInt_ne h'.1
  have := congrArg (vG π) e
  rw [vG_mul hπ hz hD', vG_mul hπ hz' hD] at this
  omega

/-- the valuation of `x ∈ ℚ(i)^×` at `π` -/
noncomputable def vF (π : GI) (x : Rat × Rat) : Int :=
  (vG π (Classical.choose (exists_rep x)) : Int) -
    vG π (ofInt (Classical.choose (Classical.choose_spec (exists_rep x))))

theorem vF_rep (hπ : PrimeEl π) {x : Rat × Rat} {z : GI} {D : Int} (h : IsRep x z D) (hx : x ≠ (0, 0)) :
    vF π x = (vG π z : Int) - vG π (ofInt D) :=
  rep_val hπ (Classical.choose_spec (Classical.choose_spec (exists_rep x))) h hx

theorem vF_mul (hπ : PrimeEl π) {x y : Rat × Rat} (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) :
    vF π (fm (-1) x y) = vF π x + vF π y := by
  obtain ⟨z, D, h⟩ := exists_rep x
  obtain ⟨z', D', h'⟩ := exists_rep y
  have hxy : fm (-1) x y ≠ (0, 0) := ThetaLaws.Ternary.InertBaseTerm.fm_ne_zero hδQ hx hy
  have hr : IsRep (fm (-1) x y) (z * z') (D * D') := by
    obtain ⟨hD, a1, a2⟩ := h
    obtain ⟨hD', b1, b2⟩ := h'
    refine ⟨Int.mul_ne_zero hD hD', ?_, ?_⟩
    · show (x.1 * y.1 + (-1) * x.2 * y.2) * ((D * D' : Int) : Rat) = ((z.re * z'.re - z.im * z'.im : Int) : Rat)
      push_cast
      grind
    · show (x.1 * y.2 + x.2 * y.1) * ((D * D' : Int) : Rat) = ((z.re * z'.im + z.im * z'.re : Int) : Rat)
      push_cast
      grind
  rw [vF_rep hπ hr hxy, vF_rep hπ h hx, vF_rep hπ h' hy, ofInt_mul', vG_mul hπ (rep_ne h hx) (rep_ne h' hy),
    vG_mul hπ (ofInt_ne h.1) (ofInt_ne h'.1)]
  omega

theorem conj_pow' (π : GI) : ∀ k : Nat, conj (π ^ k) = conj π ^ k
  | 0 => by simp only [Semiring.pow_zero]; apply ext' <;> simp [conj]
  | k + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, conj_mul', conj_pow' π k]

theorem dk_conj {k : Nat} {z : GI} (h : Dk π k z) : Dk (conj π) k (conj z) := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨conj γ, by rw [hγ, conj_mul', conj_pow']⟩

theorem conj_ne {z : GI} (hz : z ≠ 0) : conj z ≠ 0 := fun h => hz (by
  have := conj_conj z
  rw [h] at this
  rw [← this]
  apply ext' <;> simp [conj])

theorem vG_conj (hπ : PrimeEl π) (hπ' : PrimeEl (conj π)) {z : GI} (hz : z ≠ 0) :
    vG (conj π) (conj z) = vG π z := by
  obtain ⟨s1, s2⟩ := vG_spec hπ hz
  apply vG_unique hπ' (conj_ne hz) (dk_conj s1)
  intro h
  apply s2
  have := dk_conj h
  rwa [conj_conj, conj_conj] at this

theorem vF_conj (hπ : PrimeEl π) (hπ' : PrimeEl (conj π)) {x : Rat × Rat} (hx : x ≠ (0, 0)) :
    vF (conj π) (fc x) = vF π x := by
  obtain ⟨z, D, h⟩ := exists_rep x
  have hfx : fc x ≠ (0, 0) := fun e => hx (by
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only [fc] at h1 h2
    exact Prod.ext h1 (by grind))
  have hr : IsRep (fc x) (conj z) D := by
    obtain ⟨hD, a1, a2⟩ := h
    refine ⟨hD, a1, ?_⟩
    show (-x.2) * (D : Rat) = ((-z.im : Int) : Rat)
    push_cast
    grind
  have hD := vG_conj hπ hπ' (ofInt_ne h.1)
  rw [conj_ofInt] at hD
  rw [vF_rep hπ' hr hfx, vF_rep hπ h hx, vG_conj hπ hπ' (rep_ne h hx), hD]

/-- the parity of the valuation -/
noncomputable def parF (π : GI) (x : Rat × Rat) : Bool := decide (vF π x % 2 = 1)

theorem bit_add (a b : Int) : decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h1 | h1 <;> rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h2 | h2 <;>
    simp [h1, h2] <;> omega

theorem parF_mul (hπ : PrimeEl π) {x y : Rat × Rat} (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) :
    parF π (fm (-1) x y) = xor (parF π x) (parF π y) := by
  unfold parF
  rw [vF_mul hπ hx hy, bit_add]

theorem parF_equiv (hπ : PrimeEl π) {x y a b : Rat × Rat} (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (ha : a ≠ (0, 0))
    (hb : b ≠ (0, 0)) (h : fm (-1) x (fm (-1) a a) = fm (-1) y (fm (-1) b b)) : parF π x = parF π y := by
  have haa := ThetaLaws.Ternary.InertBaseTerm.fm_ne_zero hδQ ha ha
  have hbb := ThetaLaws.Ternary.InertBaseTerm.fm_ne_zero hδQ hb hb
  have e := congrArg (parF π) h
  rw [parF_mul hπ hx haa, parF_mul hπ hy hbb, parF_mul hπ ha ha, parF_mul hπ hb hb] at e
  cases h1 : parF π a <;> cases h2 : parF π b <;> cases h3 : parF π x <;> cases h4 : parF π y <;> simp_all

end Frac

/-! ## The primes over 5 and 13 -/

section Primes

theorem primeEl_of_setting (S : QModel.Setting) : PrimeEl ⟨S.c, S.d⟩ := by
  have hn : (⟨S.c, S.d⟩ : GI).norm = S.p := by simp only [norm]; have := S.norm; omega
  have hp := QModel.p_ge S
  refine ⟨fun h => ?_, by rw [hn]; omega, ?_⟩
  · rw [h] at hn
    have h0 : (0 : GI).norm = 0 := by decide
    omega
  · have hdk : ∀ z : GI, Dk ⟨S.c, S.d⟩ 1 z ↔ S.P ∣ S.phi z := by
      intro z
      rw [QModel.phi_dvd_iff]
      unfold Dk
      simp only [pow_one']
    intro x y h
    rw [hdk] at h ⊢
    rw [hdk]
    have h1 := QModel.phi_mul S x y
    have h2 : S.P ∣ S.phi x * S.phi y := by
      have := Int.dvd_sub h h1
      rwa [show S.phi (x * y) - (S.phi (x * y) - S.phi x * S.phi y) = S.phi x * S.phi y by omega] at this
    exact S.prime.int_dvd_mul h2

def P5a : QModel.Setting := ⟨2, 1, 5, QModel.prime_of_bdd (by decide) (by decide), by decide, by decide⟩
def P5b : QModel.Setting := ⟨2, -1, 5, QModel.prime_of_bdd (by decide) (by decide), by decide, by decide⟩
def P13a : QModel.Setting := ⟨3, 2, 13, QModel.prime_of_bdd (by decide) (by decide), by decide, by decide⟩
def P13b : QModel.Setting := ⟨3, -2, 13, QModel.prime_of_bdd (by decide) (by decide), by decide, by decide⟩

theorem pe5a : PrimeEl ⟨2, 1⟩ := primeEl_of_setting P5a
theorem pe5b : PrimeEl ⟨2, -1⟩ := primeEl_of_setting P5b
theorem pe13a : PrimeEl ⟨3, 2⟩ := primeEl_of_setting P13a
theorem pe13b : PrimeEl ⟨3, -2⟩ := primeEl_of_setting P13b

theorem vG_one (hπ : PrimeEl π) : vG π (ofInt 1) = 0 := by
  have h := vG_mul hπ (z := ofInt 1) (w := ofInt 1) (ofInt_ne (by decide)) (ofInt_ne (by decide))
  rw [← ofInt_mul'] at h
  simpa using h

theorem vG_five_a : vG ⟨2, 1⟩ (ofInt 5) = 1 := by
  apply vG_unique pe5a (ofInt_ne (by decide))
  · exact ⟨⟨2, -1⟩, by decide⟩
  · rintro ⟨γ, hγ⟩
    have e : (⟨2, 1⟩ : GI) ^ (1 + 1) = ⟨3, 4⟩ := by decide
    rw [e] at hγ
    have h1 := congrArg GI.re hγ
    have h2 := congrArg GI.im hγ
    simp only [ofInt, mul_re, mul_im] at h1 h2
    omega

theorem vG_five_b : vG ⟨3, 2⟩ (ofInt 5) = 0 := by
  apply vG_unique pe13a (ofInt_ne (by decide))
  · exact dk_zero _
  · rintro ⟨γ, hγ⟩
    have e : (⟨3, 2⟩ : GI) ^ (0 + 1) = ⟨3, 2⟩ := by decide
    rw [e] at hγ
    have h1 := congrArg GI.re hγ
    have h2 := congrArg GI.im hγ
    simp only [ofInt, mul_re, mul_im] at h1 h2
    omega

theorem rep_five : IsRep ((5 : Rat), (0 : Rat)) (ofInt 5) 1 := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [ofInt]

theorem five_ne : ((5 : Rat), (0 : Rat)) ≠ (0, 0) := fun h => by
  have := congrArg Prod.fst h
  simp at this

theorem parF_five_a : parF ⟨2, 1⟩ ((5 : Rat), (0 : Rat)) = true := by
  unfold parF
  rw [vF_rep pe5a rep_five five_ne, vG_five_a, vG_one pe5a]
  decide

theorem parF_five_b : parF ⟨3, 2⟩ ((5 : Rat), (0 : Rat)) = false := by
  unfold parF
  rw [vF_rep pe13a rep_five five_ne, vG_five_b, vG_one pe13a]
  decide

theorem rep_two_i : IsRep ((2 : Rat), (1 : Rat)) ⟨2, 1⟩ 1 := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp

theorem two_i_ne : ((2 : Rat), (1 : Rat)) ≠ (0, 0) := fun h => by
  have := congrArg Prod.fst h
  simp at this

theorem vG_self : vG ⟨2, 1⟩ ⟨2, 1⟩ = 1 := by
  apply vG_unique pe5a (by decide)
  · exact ⟨1, by decide⟩
  · rintro ⟨γ, hγ⟩
    have e : (⟨2, 1⟩ : GI) ^ (1 + 1) = ⟨3, 4⟩ := by decide
    rw [e] at hγ
    have h1 := congrArg GI.re hγ
    have h2 := congrArg GI.im hγ
    simp only [mul_re, mul_im] at h1 h2
    omega

theorem vG_self_conj : vG ⟨2, -1⟩ ⟨2, 1⟩ = 0 := by
  apply vG_unique pe5b (by decide)
  · exact dk_zero _
  · rintro ⟨γ, hγ⟩
    have e : (⟨2, -1⟩ : GI) ^ (0 + 1) = ⟨2, -1⟩ := by decide
    rw [e] at hγ
    have h1 := congrArg GI.re hγ
    have h2 := congrArg GI.im hγ
    simp only [mul_re, mul_im] at h1 h2
    omega

/-- `2 + i` has valuation 1 at `2 + i` and 0 at `2 - i` -/
theorem parF_two_i : parF ⟨2, 1⟩ ((2 : Rat), (1 : Rat)) = true ∧ parF ⟨2, -1⟩ ((2 : Rat), (1 : Rat)) = false := by
  unfold parF
  rw [vF_rep pe5a rep_two_i two_i_ne, vF_rep pe5b rep_two_i two_i_ne, vG_self, vG_self_conj,
    vG_one pe5a, vG_one pe5b]
  decide

end Primes

end ThetaLaws.Ternary.InertBaseVal

#print axioms ThetaLaws.Ternary.InertBaseVal.pow_one'
#print axioms ThetaLaws.Ternary.InertBaseVal.pow_add'
#print axioms ThetaLaws.Ternary.InertBaseVal.dk_zero
#print axioms ThetaLaws.Ternary.InertBaseVal.dk_pred
#print axioms ThetaLaws.Ternary.InertBaseVal.dk_le
#print axioms ThetaLaws.Ternary.InertBaseVal.pow_ne_zero
#print axioms ThetaLaws.Ternary.InertBaseVal.norm_pow
#print axioms ThetaLaws.Ternary.InertBaseVal.norm_pos
#print axioms ThetaLaws.Ternary.InertBaseVal.pow_mono
#print axioms ThetaLaws.Ternary.InertBaseVal.dk_bound
#print axioms ThetaLaws.Ternary.InertBaseVal.exists_exact
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_spec
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_unique
#print axioms ThetaLaws.Ternary.InertBaseVal.dk_split
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_mul
#print axioms ThetaLaws.Ternary.InertBaseVal.rat_rep
#print axioms ThetaLaws.Ternary.InertBaseVal.rat_rep'
#print axioms ThetaLaws.Ternary.InertBaseVal.exists_rep
#print axioms ThetaLaws.Ternary.InertBaseVal.rep_ne
#print axioms ThetaLaws.Ternary.InertBaseVal.ofInt_ne
#print axioms ThetaLaws.Ternary.InertBaseVal.ofInt_mul'
#print axioms ThetaLaws.Ternary.InertBaseVal.rep_cross
#print axioms ThetaLaws.Ternary.InertBaseVal.rep_val
#print axioms ThetaLaws.Ternary.InertBaseVal.vF_rep
#print axioms ThetaLaws.Ternary.InertBaseVal.vF_mul
#print axioms ThetaLaws.Ternary.InertBaseVal.conj_pow'
#print axioms ThetaLaws.Ternary.InertBaseVal.dk_conj
#print axioms ThetaLaws.Ternary.InertBaseVal.conj_ne
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_conj
#print axioms ThetaLaws.Ternary.InertBaseVal.vF_conj
#print axioms ThetaLaws.Ternary.InertBaseVal.bit_add
#print axioms ThetaLaws.Ternary.InertBaseVal.parF_mul
#print axioms ThetaLaws.Ternary.InertBaseVal.parF_equiv
#print axioms ThetaLaws.Ternary.InertBaseVal.primeEl_of_setting
#print axioms ThetaLaws.Ternary.InertBaseVal.pe5a
#print axioms ThetaLaws.Ternary.InertBaseVal.pe5b
#print axioms ThetaLaws.Ternary.InertBaseVal.pe13a
#print axioms ThetaLaws.Ternary.InertBaseVal.pe13b
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_one
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_five_a
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_five_b
#print axioms ThetaLaws.Ternary.InertBaseVal.rep_five
#print axioms ThetaLaws.Ternary.InertBaseVal.five_ne
#print axioms ThetaLaws.Ternary.InertBaseVal.parF_five_a
#print axioms ThetaLaws.Ternary.InertBaseVal.parF_five_b
#print axioms ThetaLaws.Ternary.InertBaseVal.rep_two_i
#print axioms ThetaLaws.Ternary.InertBaseVal.two_i_ne
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_self
#print axioms ThetaLaws.Ternary.InertBaseVal.vG_self_conj
#print axioms ThetaLaws.Ternary.InertBaseVal.parF_two_i
