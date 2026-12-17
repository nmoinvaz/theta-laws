import ThetaLaws.Integrality.Phases

/-!
# Theorem I: the constant and the valuation bookkeeping

`proofs/congruences-4.md`, Theorem I. The constant: `Ñ` as `±2^f d^{-f/4} π̄_𝔭^{-f/2} ∏_e Y_e` and its variants,
from `V_e`, `Y_e = g L(φ_e, 1)/c_E` and Lemma A. Part 1: the Galois product `∏_e ξ'_{eb}(u) = 1`. Part 2: the
`ℓ`-adic count, with `v_ℓ(μ) = v_ℓ(Δ_E)/12`. Part 3: `v_p(π̄_𝔭^{-f/2} ∏_e Y_e) ≥ 0` from the Gauss-sum product.

A discrete valuation is `DVal O v`: `v : F → ℤ` is additive on products of nonzero elements, and `O`, its valuation
ring, holds `0` and the nonzero `x` with `v(x) ≥ 0`. `Ge v x m` reads `v(x) ≥ m`, with `v(0) = ∞`. Fractional
valuations are scaled: `v(ℓ) = 4t` for the ramification of the field over which `E` has good reduction.
-/

namespace ThetaLaws.Integrality.TheoremI

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.Phases
open ThetaLaws.Weights (unit phi usum usum_id)

variable {F : Type} [CommRing F]

/-! ## Valuations -/

/-- a discrete valuation `v` with valuation ring `O` -/
structure DVal (O : F → Prop) (v : F → Int) : Prop where
  zero : O 0
  one_ne : (1 : F) ≠ 0
  ne_zero_mul : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → x * y ≠ 0
  mul : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  mem : ∀ {x : F}, x ≠ 0 → (O x ↔ 0 ≤ v x)

/-- `v(x) ≥ m`, with `v(0) = ∞` -/
def Ge (v : F → Int) (x : F) (m : Int) : Prop := x = 0 ∨ m ≤ v x

namespace DVal

variable {O : F → Prop} {v : F → Int} (h : DVal O v)
include h

theorem v_one : v 1 = 0 := by
  have := h.mul h.one_ne h.one_ne
  rw [show (1 : F) * 1 = 1 by grind] at this
  omega

theorem ne_zero_of_mul_eq_one {x y : F} (hxy : x * y = 1) : x ≠ 0 := by
  intro hx; rw [hx, show (0 : F) * y = 0 by grind] at hxy; exact h.one_ne hxy.symm

theorem v_inv {x y : F} (hxy : x * y = 1) : v y = - v x := by
  have hx := h.ne_zero_of_mul_eq_one hxy
  have hy := h.ne_zero_of_mul_eq_one (show y * x = 1 by rw [CommSemiring.mul_comm]; exact hxy)
  have := h.mul hx hy
  rw [hxy, h.v_one] at this; omega

theorem pow_ne {x : F} (hx : x ≠ 0) (k : Nat) : x ^ k ≠ 0 := by
  induction k with
  | zero => rw [Semiring.pow_zero]; exact h.one_ne
  | succ k ih => rw [Semiring.pow_succ]; exact h.ne_zero_mul ih hx

theorem v_pow {x : F} (hx : x ≠ 0) (k : Nat) : v (x ^ k) = k * v x := by
  induction k with
  | zero => rw [Semiring.pow_zero, h.v_one]; simp
  | succ k ih => rw [Semiring.pow_succ, h.mul (h.pow_ne hx k) hx, ih]; push_cast; rw [Int.add_mul, Int.one_mul]

/-- a unit of `O` has valuation 0 -/
theorem v_unit {u ui : F} (hu : O u) (hui : O ui) (h1 : u * ui = 1) : v u = 0 := by
  have hu0 := h.ne_zero_of_mul_eq_one h1
  have hui0 := h.ne_zero_of_mul_eq_one (show ui * u = 1 by rw [CommSemiring.mul_comm]; exact h1)
  have a := (h.mem hu0).1 hu
  have b := (h.mem hui0).1 hui
  have := h.v_inv h1
  omega

theorem v_neg_one : v (-1) = 0 := by
  have hn : (-1 : F) * -1 = 1 := by grind
  have := h.v_inv hn
  omega

theorem v_neg {x : F} (hx : x ≠ 0) : v (-x) = v x := by
  have hn1 : (-1 : F) ≠ 0 := h.ne_zero_of_mul_eq_one (show (-1 : F) * -1 = 1 by grind)
  rw [show -x = -1 * x by grind, h.mul hn1 hx, h.v_neg_one]; omega

theorem ge_mul {x y : F} {a b : Int} (hx : Ge v x a) (hy : Ge v y b) : Ge v (x * y) (a + b) := by
  rcases hx with hx | hx
  · left; rw [hx]; grind
  rcases hy with hy | hy
  · left; rw [hy]; grind
  by_cases hx0 : x = 0
  · left; rw [hx0]; grind
  by_cases hy0 : y = 0
  · left; rw [hy0]; grind
  right; rw [h.mul hx0 hy0]; omega

set_option linter.unusedSectionVars false in
theorem ge_val {x : F} : Ge v x (v x) := by right; exact Int.le_refl _

set_option linter.unusedSectionVars false in
theorem ge_mono {x : F} {a b : Int} (hx : Ge v x a) (hab : b ≤ a) : Ge v x b := by
  rcases hx with hx | hx
  · left; exact hx
  · right; omega

theorem ge_of_mem {x : F} (hx : O x) : Ge v x 0 := by
  by_cases hx0 : x = 0
  · left; exact hx0
  · right; exact (h.mem hx0).1 hx

theorem mem_of_ge {x : F} (hx : Ge v x 0) : O x := by
  rcases hx with hx | hx
  · rw [hx]; exact h.zero
  · by_cases hx0 : x = 0
    · rw [hx0]; exact h.zero
    · exact (h.mem hx0).2 hx

theorem ge_neg {x : F} {a : Int} (hx : Ge v x a) : Ge v (-x) a := by
  rcases hx with hx | hx
  · left; rw [hx]; grind
  · by_cases hx0 : x = 0
    · left; rw [hx0]; grind
    · right; rw [h.v_neg hx0]; exact hx

theorem ge_lprod (P : Nat → Bool) (g : Nat → F) (m : Int) : ∀ l : List Nat, (∀ e ∈ l, P e = true → Ge v (g e) m) →
    Ge v ((l.map (fun e => if P e then g e else 1)).prod) ((l.countP P : Nat) * m)
  | [], _ => by right; simp [h.v_one]
  | e :: l, H => by
    simp only [List.map_cons, List.prod_cons, List.countP_cons]
    have ih := ge_lprod P g m l (fun x hx => H x (by simp [hx]))
    by_cases hP : P e = true
    · have := h.ge_mul (H e (by simp) hP) ih
      simp only [hP, ↓reduceIte]
      refine h.ge_mono this ?_
      push_cast; rw [Int.add_mul, Int.one_mul]; omega
    · have h1 : Ge v (1 : F) 0 := by right; rw [h.v_one]; exact Int.le_refl _
      have := h.ge_mul h1 ih
      simp only [hP, ↓reduceIte, Bool.false_eq_true]
      refine h.ge_mono this ?_
      simp

/-- `v(∏_e g(e)) ≥ f m` when each `v(g(e)) ≥ m`, `f = φ(n)` -/
theorem ge_uprod (n : Nat) (g : Nat → F) (m : Int) (H : ∀ e, unit n e = true → Ge v (g e) m) :
    Ge v (uprod n g) ((phi n : Nat) * m) :=
  h.ge_lprod (unit n) g m (List.range n) (fun e _ he => H e he)

end DVal

/-! ## The constant -/

theorem uprod_congr {n : Nat} {f g : Nat → F} (H : ∀ e, unit n e = true → f e = g e) : uprod n f = uprod n g := by
  unfold uprod; congr 1; apply List.map_congr_left; intro e _
  by_cases he : unit n e = true
  · simp only [he, ↓reduceIte]; exact H e he
  · simp [he]

theorem uprod_smul (n : Nat) (K : F) (g : Nat → F) : uprod n (fun e => K * g e) = K ^ phi n * uprod n g := by
  rw [uprod_mul, uprod_const]

/-- **Theorem I, the constant, first step.** With `V_e = c κ^{1/4} q^{1/4} ζ_E L(φ_e, 1)/(r c_E)` (`hV`),
`Y_e = g L(φ_e, 1)/c_E` (`lemmaE_Y`) and Lemma A as `c/r = 2 d^{-1/4}` (`lemmaA_r`: `r = d^{1/4}/2`, `c = 1` at
`d ≥ 7`, `r = 2^{1/4}`, `c = 2` at `d = 2`), `∏_e V_e = (2 d^{-1/4} κ^{1/4} q^{1/4} ζ_E g^{-1})^f ∏_e Y_e`. -/
theorem prod_V (n : Nat) (V Y L : Nat → F) (c K4 q4 ζ ri cEi g gi D4i : F) (hg : g * gi = 1)
    (hV : ∀ e, V e = c * K4 * q4 * ζ * L e * ri * cEi) (lemmaE_Y : ∀ e, Y e = g * L e * cEi)
    (lemmaA_r : c * ri = 2 * D4i) :
    uprod n V = (2 * D4i * K4 * q4 * ζ * gi) ^ phi n * uprod n Y := by
  rw [← uprod_smul]
  apply uprod_congr
  intro e _
  rw [hV, lemmaE_Y]
  have : c * K4 * q4 * ζ * L e * ri * cEi = (c * ri) * K4 * q4 * ζ * (g * gi) * L e * cEi := by rw [hg]; grind
  rw [this, lemmaA_r]; grind

/-- `ζ_E^{4m} = 1`, as `ζ_E² = ±1` (Lemma A) -/
theorem zeta_four (ζ : F) (lemmaA_zeta : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1) (m : Nat) : ζ ^ (4 * m) = 1 := by
  rw [pow_mul_nat]
  have : ζ ^ 4 = 1 := by
    rcases lemmaA_zeta with h | h
    · rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by grind, h]; grind
    · rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by grind, h]; grind
  rw [this, Semiring.one_pow]

theorem zeta_two_sq (ζ : F) (lemmaA_zeta : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1) (m : Nat) : (ζ ^ (2 * m)) ^ 2 = 1 := by
  rw [← pow_mul_comm, show 2 * (2 * m) = 4 * m by omega, zeta_four ζ lemmaA_zeta]

/-- **Theorem I, the constant of (61) at split `p`**: `Ñ = (-1)^{f/4} (π̄_𝔭/π_𝔭)^{f/4} ∏_e V_e`, with `f = 4m`,
`κ = 1`, `q = p = π_𝔭 π̄_𝔭` and `g = π̄_𝔭`, is `(-1)^m 2^f d^{-f/4} π̄_𝔭^{-f/2} ∏_e Y_e`. -/
theorem const61_split {n m : Nat} (hf : phi n = 4 * m) (V Y L : Nat → F)
    (c q4 ζ ri cEi D4i pp ppi pb pbi Nt : F) (hpp : pp * ppi = 1) (hpb : pb * pbi = 1)
    (hq4 : q4 ^ 4 = pp * pb) (lemmaA_zeta : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1)
    (hV : ∀ e, V e = c * 1 * q4 * ζ * L e * ri * cEi) (lemmaE_Y : ∀ e, Y e = pb * L e * cEi)
    (lemmaA_r : c * ri = 2 * D4i)
    (law61 : Nt = (-1) ^ m * (pb * ppi) ^ m * uprod n V) :
    Nt = (-1) ^ m * 2 ^ phi n * D4i ^ phi n * pbi ^ (2 * m) * uprod n Y := by
  rw [law61, prod_V n V Y L c 1 q4 ζ ri cEi pb pbi D4i hpb hV lemmaE_Y lemmaA_r, hf]
  have hq : (q4 ^ m) ^ 4 = pp ^ m * pb ^ m := by rw [← pow_swap, hq4, CommSemiring.mul_pow]
  have hz : (ζ ^ m) ^ 4 = 1 := by rw [← pow_mul_comm]; exact zeta_four ζ lemmaA_zeta m
  simp only [CommSemiring.mul_pow, pow_mul_comm, Semiring.one_pow]
  have a := pow_inv pp ppi hpp m
  have b := pow_inv pb pbi hpb m
  generalize pp ^ m = P at *
  generalize ppi ^ m = Pi at *
  generalize pb ^ m = Q at *
  generalize pbi ^ m = Qi at *
  generalize q4 ^ m = R at *
  generalize ζ ^ m = Z at *
  grind

/-- **Theorem I, the constant of (61) at inert `p`**: `π_𝔭 = π̄_𝔭 = p`, `q = p²`, `g = p`, so
`Ñ = (-1)^m 2^f d^{-f/4} p^{-f/2} ∏_e Y_e`. -/
theorem const61_inert {n m : Nat} (hf : phi n = 4 * m) (V Y L : Nat → F)
    (c q4 ζ ri cEi D4i p pi Nt : F) (hp : p * pi = 1)
    (hq4 : q4 ^ 4 = p ^ 2) (lemmaA_zeta : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1)
    (hV : ∀ e, V e = c * 1 * q4 * ζ * L e * ri * cEi) (lemmaE_Y : ∀ e, Y e = p * L e * cEi)
    (lemmaA_r : c * ri = 2 * D4i)
    (law61 : Nt = (-1) ^ m * (p * pi) ^ m * uprod n V) :
    Nt = (-1) ^ m * 2 ^ phi n * D4i ^ phi n * pi ^ (2 * m) * uprod n Y := by
  rw [law61, prod_V n V Y L c 1 q4 ζ ri cEi p pi D4i hp hV lemmaE_Y lemmaA_r, hf, hp, Semiring.one_pow]
  have hq : (q4 ^ m) ^ 4 = (p ^ m) ^ 2 := by rw [← pow_swap, hq4, pow_swap]
  have hz : (ζ ^ m) ^ 4 = 1 := by rw [← pow_mul_comm]; exact zeta_four ζ lemmaA_zeta m
  simp only [CommSemiring.mul_pow, pow_mul_comm, Semiring.one_pow]
  have b := pow_inv p pi hp m
  generalize p ^ m = Q at *
  generalize pi ^ m = Qi at *
  generalize q4 ^ m = R at *
  generalize ζ ^ m = Z at *
  grind

/-- **Theorem I, the constant of (63)**: `Ñ = μ(π_𝔭) (π̄_𝔭/√p)^{f/2} ∏_e V_e`, `f = 2m`, `μ = ±1`, with
`κ = d` (`V_e` carries `(dp)^{1/4}`, so `κ^{1/4} = d^{1/4}`), `q^{1/4} = p^{1/4}` with `(p^{1/4})² = √p`, and
`g = √-d π̄_𝔭`, is `σ 2^f (-d)^{-f/2} π̄_𝔭^{-f/2} ∏_e Y_e` with `σ² = 1`, where `w = √-d`, `w² = -d`. -/
theorem const63 {n m : Nat} (hf : phi n = 2 * m) (V Y L : Nat → F)
    (c q4 ζ ri cEi D4 D4i pb pbi sp spi w wi μs Nt : F) (hpb : pb * pbi = 1) (hsp : sp * spi = 1)
    (hw : w * wi = 1) (hD4 : D4 * D4i = 1) (hμ : μs ^ 2 = 1)
    (hq4 : q4 ^ 2 = sp) (lemmaA_zeta : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1)
    (hV : ∀ e, V e = c * D4 * q4 * ζ * L e * ri * cEi) (lemmaE_Y : ∀ e, Y e = (w * pb) * L e * cEi)
    (lemmaA_r : c * ri = 2 * D4i)
    (law63 : Nt = μs * (pb * spi) ^ m * uprod n V) :
    ∃ σ : F, σ ^ 2 = 1 ∧ Nt = σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y := by
  have hg : (w * pb) * (wi * pbi) = 1 := by
    rw [show (w * pb) * (wi * pbi) = (w * wi) * (pb * pbi) by grind, hw, hpb]; grind
  rw [law63, prod_V n V Y L c D4 q4 ζ ri cEi (w * pb) (wi * pbi) D4i hg hV lemmaE_Y lemmaA_r, hf]
  refine ⟨μs * ζ ^ (2 * m), ?_, ?_⟩
  · rw [CommSemiring.mul_pow, hμ, zeta_two_sq ζ lemmaA_zeta]; grind
  · have hq : (q4 ^ m) ^ 2 = sp ^ m := by rw [← pow_swap, hq4]
    simp only [CommSemiring.mul_pow, pow_mul_comm, pow_swap _ 2 m]
    have a := pow_inv D4 D4i hD4 m
    have b := pow_inv pb pbi hpb m
    have s := pow_inv sp spi hsp m
    generalize D4 ^ m = A at *
    generalize D4i ^ m = Ai at *
    generalize pb ^ m = Q at *
    generalize pbi ^ m = Qi at *
    generalize sp ^ m = S at *
    generalize spi ^ m = Si at *
    generalize ζ ^ m = Z at *
    generalize (2 : F) ^ m = T at *
    generalize wi ^ m = Wi at *
    generalize q4 ^ m = R at *
    grind

/-- **Theorem I, the constant of (62)**: `Ñ = μ(π) (i π̄_𝔭/√p)^{f/2} ∏_e V_e`, `f = 2m`, `κ = 1`, `g = π̄_𝔭`, is
`σ i^{f/2} 2^f d^{-f/4} π̄_𝔭^{-f/2} ∏_e Y_e` with `σ² = 1`: the first form of (61) times `i^{f/2}`. -/
theorem const62 {n m : Nat} (hf : phi n = 2 * m) (V Y L : Nat → F)
    (c q4 ζ ri cEi D4i pb pbi sp spi ii μs Nt : F) (hpb : pb * pbi = 1) (hsp : sp * spi = 1) (hμ : μs ^ 2 = 1)
    (hq4 : q4 ^ 2 = sp) (lemmaA_zeta : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1)
    (hV : ∀ e, V e = c * 1 * q4 * ζ * L e * ri * cEi) (lemmaE_Y : ∀ e, Y e = pb * L e * cEi)
    (lemmaA_r : c * ri = 2 * D4i)
    (law62 : Nt = μs * (ii * pb * spi) ^ m * uprod n V) :
    ∃ σ : F, σ ^ 2 = 1 ∧ Nt = σ * ii ^ m * 2 ^ phi n * D4i ^ phi n * pbi ^ m * uprod n Y := by
  rw [law62, prod_V n V Y L c 1 q4 ζ ri cEi pb pbi D4i hpb hV lemmaE_Y lemmaA_r, hf]
  refine ⟨μs * ζ ^ (2 * m), ?_, ?_⟩
  · rw [CommSemiring.mul_pow, hμ, zeta_two_sq ζ lemmaA_zeta]; grind
  · have hq : (q4 ^ m) ^ 2 = sp ^ m := by rw [← pow_swap, hq4]
    simp only [CommSemiring.mul_pow, pow_mul_comm, Semiring.one_pow]
    have b := pow_inv pb pbi hpb m
    have s := pow_inv sp spi hsp m
    generalize D4i ^ m = Ai at *
    generalize pb ^ m = Q at *
    generalize pbi ^ m = Qi at *
    generalize sp ^ m = S at *
    generalize spi ^ m = Si at *
    generalize ζ ^ m = Z at *
    generalize (2 : F) ^ m = T at *
    generalize ii ^ m = I at *
    generalize q4 ^ m = R at *
    grind

/-- **Theorem I, the constant of (62), the root**: `i^{f/2} d^{-f/4} = (-1/√-d)^{f/2}`, with `√-d = i √d` and
`d^{1/4}` the square root of `√d`. -/
theorem i_root (m : Nat) (ii sd D4 D4i w wi : F) (hii : ii ^ 2 = -1) (hw : w = ii * sd) (hww : w * wi = 1)
    (hD : D4 ^ 2 = sd) (hD4 : D4 * D4i = 1) :
    ii ^ m * D4i ^ (2 * m) = (-wi) ^ m := by
  rw [pow_mul_nat, ← CommSemiring.mul_pow]
  congr 1
  have hx : w * (-(ii * D4i ^ 2)) = 1 := by
    rw [hw, ← hD, show ii * D4 ^ 2 * -(ii * D4i ^ 2) = -(ii ^ 2) * (D4 * D4i) ^ 2 by grind, hii, hD4]; grind
  have : wi = -(ii * D4i ^ 2) := by
    calc wi = wi * (w * (-(ii * D4i ^ 2))) := by rw [hx]; grind
      _ = (w * wi) * (-(ii * D4i ^ 2)) := by grind
      _ = -(ii * D4i ^ 2) := by rw [hww]; grind
  rw [this]; grind

/-! ## Part 1: the Galois product -/

/-- **Theorem I, part 1**: `∏_e ξ'_{eb}(u) = χ'(u)^{b Σ_e e} = 1`, as `χ'(u)^n = 1` and `Σ_e e ≡ 0 (mod n)`; in (63)
also `χ_E(ū)^f = 1`, as `f` is even. -/
theorem part1_galois {n : Nat} (hn : 3 ≤ n) (x xE : F) (b : Nat) (hx : x ^ n = 1) (hxE : xE ^ 2 = 1) :
    uprod n (fun e => x ^ (b * e)) = 1 ∧ xE ^ phi n * uprod n (fun e => x ^ (b * e)) = 1 := by
  have h1 : uprod n (fun e => x ^ (b * e)) = 1 := by
    rw [uprod_pow]
    have : usum n (fun e => b * e) = b * usum n (fun e => e) := ThetaLaws.Weights.usum_mul n b _
    rw [this]
    obtain ⟨k, hk⟩ : n ∣ usum n (fun e => e) := Nat.dvd_of_mod_eq_zero (usum_id_mod hn)
    rw [hk, show b * (n * k) = n * (b * k) by rw [Nat.mul_left_comm], pow_mul_nat, hx, Semiring.one_pow]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hf : phi n = 2 * (phi n / 2) := by have := phi_even hn; omega
  rw [hf, pow_mul_nat, hxE, Semiring.one_pow]; grind

/-! ## Part 2: `ℓ`-integrality -/

/-- **Theorem I, part 2, the product.** If `2N_P Y_e = -μ S_e` with `S_e = Σ_t ξ'_e(t) Σ_i λ'(itP, tP)` integral
(`lemmaE_slopes`: Lemma E, with the `a'_1` terms summing to 0, and every `λ'` integral by [AEC VII.3.1]), and
`Ñ = C ∏_e Y_e`, then `v(Ñ) ≥ v(C) - f v(2N_P) + f v(μ)`. -/
theorem part2_product {O : F → Prop} {v : F → Int} (hv : DVal O v) (n : Nat) (Y S : Nat → F) (C N2 N2i μ Nt : F)
    (hN : N2 * N2i = 1)
    (lemmaE_slopes : ∀ e, unit n e = true → N2 * Y e = -(μ * S e) ∧ O (S e))
    (hNt : Nt = C * uprod n Y) :
    Ge v Nt (v C - (phi n : Nat) * v N2 + (phi n : Nat) * v μ) := by
  have hY : uprod n Y = N2i ^ phi n * uprod n (fun e => N2 * Y e) := by
    rw [uprod_mul, uprod_const, ← Semiring.mul_assoc, ← CommSemiring.mul_pow, CommSemiring.mul_comm N2i N2, hN,
      Semiring.one_pow]; grind
  have hprod : Ge v (uprod n (fun e => N2 * Y e)) ((phi n : Nat) * v μ) := by
    apply hv.ge_uprod
    intro e he
    obtain ⟨h1, h2⟩ := lemmaE_slopes e he
    rw [h1]
    have := hv.ge_mul (hv.ge_val (x := μ)) (hv.ge_of_mem h2)
    rw [Int.add_zero] at this
    exact hv.ge_neg this
  have hNi : Ge v (N2i ^ phi n) (-((phi n : Nat) * v N2)) := by
    have hN0 := hv.ne_zero_of_mul_eq_one (show N2i * N2 = 1 by rw [CommSemiring.mul_comm]; exact hN)
    right; rw [hv.v_pow hN0, hv.v_inv hN]; rw [Int.mul_neg]; exact Int.le_refl _
  rw [hNt, hY, ← Semiring.mul_assoc]
  have := hv.ge_mul (hv.ge_mul (hv.ge_val (x := C)) hNi) hprod
  refine hv.ge_mono this ?_
  omega

/-- `12 v(μ) = v(Δ_E)`, from `Δ_E = μ^{12} Δ'` with `Δ'` a unit (`serreTate`: the model of `ω' = μ ω_E` has good
reduction over `K_𝔩(E[m])` [ST]) -/
theorem v_mu {O : F → Prop} {v : F → Int} (hv : DVal O v) (μ Δ Δ' Δ'i : F) (hμ : μ ≠ 0)
    (oΔ' : O Δ') (oΔ'i : O Δ'i) (hΔ' : Δ' * Δ'i = 1) (serreTate : Δ = μ ^ 12 * Δ') :
    12 * v μ = v Δ := by
  have hΔ'0 := hv.ne_zero_of_mul_eq_one hΔ'
  rw [serreTate, hv.mul (hv.pow_ne hμ 12) hΔ'0, hv.v_pow hμ, hv.v_unit oΔ' oΔ'i hΔ']
  simp

/-- **Theorem I, part 2, at `ℓ = d ≥ 7`** in (61), (62): `v(d) = 4t`, `|Δ_E| = d³` (Lemma A), so `v(μ) = t`, and
`d^{-f/4}` (`v(d^{1/4}) = t`) cancels against `v(∏_e 2N_P Y_e) ≥ f t`. `C = U d^{-f/4}` with `U` an `ℓ`-unit
(`2^f`, `±1`, `π̄_𝔭`, `i`), and `2N_P = 2p` an `ℓ`-unit. -/
theorem part2_d {O : F → Prop} {v : F → Int} (hv : DVal O v) (n t : Nat) (Y S : Nat → F)
    (U Ui D4 D4i N2 N2i μ dd sgn Δ' Δ'i Nt : F)
    (oU : O U) (oUi : O Ui) (hU : U * Ui = 1) (oN2 : O N2) (oN2i : O N2i) (hN : N2 * N2i = 1)
    (hD4 : D4 * D4i = 1) (hD : D4 ^ 4 = dd) (hdd : dd ≠ 0) (hvd : v dd = 4 * t) (hsgn : sgn ^ 2 = 1) (hμ : μ ≠ 0)
    (oΔ' : O Δ') (oΔ'i : O Δ'i) (hΔ' : Δ' * Δ'i = 1)
    (lemmaA_disc : Δ' * μ ^ 12 = sgn * dd ^ 3)
    (lemmaE_slopes : ∀ e, unit n e = true → N2 * Y e = -(μ * S e) ∧ O (S e))
    (hNt : Nt = U * D4i ^ phi n * uprod n Y) : O Nt := by
  have hD40 := hv.ne_zero_of_mul_eq_one hD4
  have hD4i0 := hv.ne_zero_of_mul_eq_one (show D4i * D4 = 1 by rw [CommSemiring.mul_comm]; exact hD4)
  have hU0 := hv.ne_zero_of_mul_eq_one hU
  have vD4 : v D4 = t := by
    have := hv.v_pow hD40 4; rw [hD, hvd] at this; push_cast at this; omega
  have vsgn : v sgn = 0 := by
    have hs : sgn * sgn = 1 := by rw [← hsgn]; grind
    have := hv.v_inv hs
    omega
  have vμ : v μ = t := by
    have hsgn0 := hv.ne_zero_of_mul_eq_one (show sgn * sgn = 1 by rw [← hsgn]; grind)
    have e1 : sgn * dd ^ 3 = μ ^ 12 * Δ' := by rw [← lemmaA_disc]; grind
    have := v_mu hv μ (sgn * dd ^ 3) Δ' Δ'i hμ oΔ' oΔ'i hΔ' e1.symm.symm
    rw [hv.mul hsgn0 (hv.pow_ne hdd 3), hv.v_pow hdd, vsgn, hvd] at this
    push_cast at this; omega
  have := part2_product hv n Y S (U * D4i ^ phi n) N2 N2i μ Nt hN lemmaE_slopes hNt
  rw [hv.mul hU0 (hv.pow_ne hD4i0 _), hv.v_unit oU oUi hU, hv.v_pow hD4i0, hv.v_inv hD4, vD4,
    hv.v_unit oN2 oN2i hN, vμ] at this
  apply hv.mem_of_ge
  refine hv.ge_mono this ?_
  rw [Int.mul_neg]; omega

/-- **Theorem I, part 2, at `d = 2`, `ℓ = 2`**: `v(2) = 4t`, `|Δ_E| = 2⁹` (Lemma A), so `v(μ) = 3t`. The constant is
`2^f 2^{-f/4} = 2^{3f/4}` times a unit, against `(2N_P)^{-f} = (2p)^{-f}` and `v(∏_e 2N_P Y_e) ≥ 3ft`. -/
theorem part2_two {O : F → Prop} {v : F → Int} (hv : DVal O v) (n t : Nat) (Y S : Nat → F)
    (U Ui D4 D4i P Pi h2 μ sgn Δ' Δ'i Nt : F)
    (oU : O U) (oUi : O Ui) (hU : U * Ui = 1) (oP : O P) (oPi : O Pi) (hP : P * Pi = 1) (h2_ : 2 * h2 = 1)
    (hD4 : D4 * D4i = 1) (hD : D4 ^ 4 = 2) (hv2 : v 2 = 4 * t) (hsgn : sgn ^ 2 = 1) (hμ : μ ≠ 0)
    (oΔ' : O Δ') (oΔ'i : O Δ'i) (hΔ' : Δ' * Δ'i = 1)
    (lemmaA_disc : Δ' * μ ^ 12 = sgn * 2 ^ 9)
    (lemmaE_slopes : ∀ e, unit n e = true → (2 * P) * Y e = -(μ * S e) ∧ O (S e))
    (hNt : Nt = U * 2 ^ phi n * D4i ^ phi n * uprod n Y) : O Nt := by
  have hD40 := hv.ne_zero_of_mul_eq_one hD4
  have hD4i0 := hv.ne_zero_of_mul_eq_one (show D4i * D4 = 1 by rw [CommSemiring.mul_comm]; exact hD4)
  have hU0 := hv.ne_zero_of_mul_eq_one hU
  have hP0 := hv.ne_zero_of_mul_eq_one hP
  have h20 := hv.ne_zero_of_mul_eq_one h2_
  have vD4 : v D4 = t := by
    have := hv.v_pow hD40 4; rw [hD, hv2] at this; push_cast at this; omega
  have vμ : v μ = 3 * t := by
    have hsgn0 := hv.ne_zero_of_mul_eq_one (show sgn * sgn = 1 by rw [← hsgn]; grind)
    have vsgn : v sgn = 0 := by
      have := hv.v_inv (show sgn * sgn = 1 by rw [← hsgn]; grind); omega
    have e1 : sgn * 2 ^ 9 = μ ^ 12 * Δ' := by rw [← lemmaA_disc]; grind
    have := v_mu hv μ (sgn * 2 ^ 9) Δ' Δ'i hμ oΔ' oΔ'i hΔ' e1
    rw [hv.mul hsgn0 (hv.pow_ne h20 9), hv.v_pow h20, vsgn, hv2] at this
    push_cast at this; omega
  have hN : (2 * P) * (h2 * Pi) = 1 := by rw [show (2 * P) * (h2 * Pi) = (2 * h2) * (P * Pi) by grind, h2_, hP]; grind
  have := part2_product hv n Y S (U * 2 ^ phi n * D4i ^ phi n) (2 * P) (h2 * Pi) μ Nt hN lemmaE_slopes hNt
  rw [hv.mul (hv.ne_zero_mul hU0 (hv.pow_ne h20 _)) (hv.pow_ne hD4i0 _), hv.mul hU0 (hv.pow_ne h20 _),
    hv.v_unit oU oUi hU, hv.v_pow h20, hv.v_pow hD4i0, hv.v_inv hD4, vD4, hv.mul h20 hP0, hv.v_unit oP oPi hP,
    hv2, vμ] at this
  apply hv.mem_of_ge
  refine hv.ge_mono this ?_
  rw [Int.mul_neg]
  have : (0 : Int) ≤ (phi n : Nat) * t := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  grind

/-- **Theorem I, part 2, where `μ = 1`**: at `ℓ ∤ 2dp` with the minimal model, and at `ℓ = 2` for `d ≥ 7`, where `E`
has good reduction (conductor `d²`). The constant is `2^f` times an `ℓ`-unit, against `(2N_P)^{-f}` with
`N_P` an `ℓ`-unit (`p`, or `dp` in (63) at `ℓ ∤ dp`). -/
theorem part2_good {O : F → Prop} {v : F → Int} (hv : DVal O v) (n : Nat) (Y S : Nat → F)
    (U Ui P Pi h2 Nt : F)
    (oU : O U) (oUi : O Ui) (hU : U * Ui = 1) (oP : O P) (oPi : O Pi) (hP : P * Pi = 1) (h2_ : 2 * h2 = 1)
    (lemmaE_slopes : ∀ e, unit n e = true → (2 * P) * Y e = -(1 * S e) ∧ O (S e))
    (hNt : Nt = U * 2 ^ phi n * uprod n Y) : O Nt := by
  have hU0 := hv.ne_zero_of_mul_eq_one hU
  have hP0 := hv.ne_zero_of_mul_eq_one hP
  have h20 := hv.ne_zero_of_mul_eq_one h2_
  have hN : (2 * P) * (h2 * Pi) = 1 := by rw [show (2 * P) * (h2 * Pi) = (2 * h2) * (P * Pi) by grind, h2_, hP]; grind
  have := part2_product hv n Y S (U * 2 ^ phi n) (2 * P) (h2 * Pi) 1 Nt hN lemmaE_slopes hNt
  rw [hv.mul hU0 (hv.pow_ne h20 _), hv.v_unit oU oUi hU, hv.v_pow h20, hv.mul h20 hP0, hv.v_unit oP oPi hP,
    hv.v_one] at this
  apply hv.mem_of_ge
  refine hv.ge_mono this ?_
  rw [Int.mul_add]; omega

/-! ## Part 3: `p`-integrality at split `p` -/

/-- **Theorem I, part 3.** At split `p`, with `v(π̄_𝔭) = 1` and `v(π_𝔭) = 0` (`i_p` induces `𝔭̄`): Theorem C or C\*
puts `-Ω_p λ_{e,𝔭}(2ϑ) ε(0, λ_{e,𝔭})^{-1} L(φ_e, 1)/c_E` in `𝔇` (`theoremC`); `ε(0, λ_{e,𝔭}) = 𝒢_e λ_{e,𝔭}(p)`
with `v(λ_{e,𝔭}(p)) = -1` (`theoremC_propP`); and the Gauss sums pair, `𝒢_e 𝒢_{n-e} = χ(-1)^e p` (`gauss_pair`), so
`∏_e 𝒢_e = (χ(-1) p)^{f/2}`. Then `v(∏_e L(φ_e, 1)/c_E) ≥ -f/2`, and with `Y_e = π̄_𝔭 L(φ_e, 1)/c_E`,
`π̄_𝔭^{-f/2} ∏_e Y_e ∈ 𝔇`. Weaker than the page: `Ω_p` and `λ_{e,𝔭}(2ϑ)` are units by hypothesis. -/
theorem part3 {O : F → Prop} {v : F → Int} (hv : DVal O v) {n m : Nat} (hn : 3 ≤ n) (hf : phi n = 2 * m)
    (Lc Y eps epsi G lp lam lami : Nat → F) (Om Omi s pp ppi pb pbi : F)
    (oOmi : O Omi) (hOm : Om * Omi = 1)
    (hlam : ∀ e, O (lam e) ∧ O (lami e) ∧ lam e * lami e = 1)
    (heps : ∀ e, eps e * epsi e = 1)
    (theoremC : ∀ e, unit n e = true → O (-(Om * lam e * epsi e * Lc e)))
    (theoremC_propP : ∀ e, unit n e = true → eps e = G e * lp e ∧ lp e ≠ 0 ∧ v (lp e) = -1)
    (hs : s * s = 1) (hse : ∀ e, unit n e = true → s ^ e = s)
    (gauss_pair : ∀ e, e < n → unit n e = true → G e * G (n - e) = s ^ e * (pp * pb))
    (opp : O pp) (oppi : O ppi) (hpp : pp * ppi = 1) (hpb : pb * pbi = 1) (vpb : v pb = 1)
    (lemmaE_Y : ∀ e, Y e = pb * Lc e) :
    O (pbi ^ m * uprod n Y) := by
  have hpb0 := hv.ne_zero_of_mul_eq_one hpb
  have hs0 := hv.ne_zero_of_mul_eq_one hs
  have hpp0 := hv.ne_zero_of_mul_eq_one hpp
  have vs : v s = 0 := by have := hv.v_inv hs; omega
  have vpp : v pp = 0 := hv.v_unit opp oppi hpp
  -- `L_e/c_E = -(Ω_p λ_e)^{-1} 𝒢_e λ_e(p) Z_e`
  have hL : ∀ e, unit n e = true →
      Lc e = (-(Omi * lami e)) * G e * lp e * (-(Om * lam e * epsi e * Lc e)) := by
    intro e he
    obtain ⟨h1, _, _⟩ := theoremC_propP e he
    obtain ⟨_, _, h3⟩ := hlam e
    have h4 := heps e
    rw [show (-(Omi * lami e)) * G e * lp e * (-(Om * lam e * epsi e * Lc e))
      = (-(Omi * lami e)) * (G e * lp e) * (-(Om * lam e * epsi e * Lc e)) by grind, ← h1]
    have : Lc e = Lc e * ((Om * Omi) * (lam e * lami e) * (eps e * epsi e)) := by rw [hOm, h3, h4]; grind
    conv => lhs; rw [this]
    grind
  have hprod : uprod n Lc = uprod n (fun e => -(Omi * lami e)) * uprod n G * uprod n lp
      * uprod n (fun e => -(Om * lam e * epsi e * Lc e)) := by
    rw [← uprod_mul, ← uprod_mul, ← uprod_mul]
    unfold uprod; congr 1; apply List.map_congr_left; intro e _
    by_cases he : unit n e = true
    · simp only [he, ↓reduceIte]; exact hL e he
    · simp [he]
  have g1 : Ge v (uprod n (fun e => -(Omi * lami e))) ((phi n : Nat) * 0) :=
    hv.ge_uprod n _ 0 (fun e _ => hv.ge_of_mem (by
      have := (hlam e).2.1
      exact hv.mem_of_ge (hv.ge_neg (by
        have := hv.ge_mul (hv.ge_of_mem oOmi) (hv.ge_of_mem (hlam e).2.1); rwa [Int.add_zero] at this))))
  have g2 : Ge v (uprod n G) m := by
    rw [gauss_prod hn G s (pp * pb) hse gauss_pair, hf, show 2 * m / 2 = m by omega]
    right
    rw [hv.v_pow (hv.ne_zero_mul hs0 (hv.ne_zero_mul hpp0 hpb0)), hv.mul hs0 (hv.ne_zero_mul hpp0 hpb0),
      hv.mul hpp0 hpb0, vs, vpp, vpb]
    simp
  have g3 : Ge v (uprod n lp) ((phi n : Nat) * (-1)) :=
    hv.ge_uprod n lp (-1) (fun e he => by
      obtain ⟨_, h2, h3⟩ := theoremC_propP e he
      right; rw [h3]; exact Int.le_refl _)
  have g4 : Ge v (uprod n (fun e => -(Om * lam e * epsi e * Lc e))) ((phi n : Nat) * 0) :=
    hv.ge_uprod n _ 0 (fun e he => hv.ge_of_mem (theoremC e he))
  have gL : Ge v (uprod n Lc) (-(m : Int)) := by
    rw [hprod]
    have := hv.ge_mul (hv.ge_mul (hv.ge_mul g1 g2) g3) g4
    refine hv.ge_mono this ?_
    rw [hf]; push_cast; omega
  have hY : pbi ^ m * uprod n Y = pb ^ m * uprod n Lc := by
    have : uprod n Y = pb ^ phi n * uprod n Lc := by
      rw [← uprod_const, ← uprod_mul]; unfold uprod; congr 1; apply List.map_congr_left; intro e _
      rw [lemmaE_Y]
    rw [this, hf, show 2 * m = m + m by omega, Semiring.pow_add]
    have := pow_inv pb pbi hpb m
    generalize pb ^ m = Q at *
    generalize pbi ^ m = Qi at *
    grind
  rw [hY]
  apply hv.mem_of_ge
  have := hv.ge_mul (show Ge v (pb ^ m) m by right; rw [hv.v_pow hpb0, vpb]; simp) gL
  refine hv.ge_mono this ?_
  omega

end ThetaLaws.Integrality.TheoremI
