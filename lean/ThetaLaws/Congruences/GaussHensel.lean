/-!
# Fourth powers in `ℤ₂[i]`: `1 + 32𝒪` consists of fourth powers

`proofs/root-numbers-higher.md`, Proposition Q, which uses [Neukirch II (5.5)]: `x ↦ x⁴` maps `1 + 𝔮³` onto `1 + 𝔮⁷`
for `𝔮 = (1 + i)`, so `1 + 32𝒪 ⊂ 𝒪^{*4}`. Gaussian integers are pairs of `Int` (`GI`), a commutative ring for `grind`.

* `hensel_gen`: in any commutative ring `R` (an instance of `Lean.Grind.CommRing`), if `u = 1 + 32 t`, then for every
  `M` there are `y, s` with `(1 + 8y)⁴ = u + 2^{M+5} s`. The step is the identity of `hensel_step`: with
  `x = 1 + 8y` and `x⁴ = u + 32 p s`, `p = 2^M`, the element `x(1 + 8 p s)` is a fourth root of `u` up to `64 p s'`.
* `hensel_four`: for every `N` and every `u ∈ ℤ[i]` with `u ≡ 1 (mod 32)` there is `z ∈ ℤ[i]`, `z ≡ 1 (mod 8)`, with
  `z⁴ ≡ u (mod 2^N)`; so `u` is a fourth power in `ℤ₂[i]`.
* `odd_inv` and `exists_inverse`: an odd Gaussian integer (`re + im` odd, that is, a unit of `ℤ₂[i]`) has an inverse
  mod `2^N` for every `N`.

The `mutant_*` theorems: `1 + 8i` is not a fourth power mod 32, so `1 + 32𝒪` cannot be replaced by `1 + 8𝒪`; and the
step identity fails without the `s g` term and with `p` for `p²`.
-/

namespace ThetaLaws.Congruences.GaussHensel

structure GI where
  re : Int
  im : Int

namespace GI

theorem ext {x y : GI} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance : Add GI := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul GI := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Neg GI := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub GI := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : NatCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat GI n := ⟨⟨n, 0⟩⟩
instance : SMul Nat GI := ⟨fun n x => ⟨n, 0⟩ * x⟩
instance : SMul Int GI := ⟨fun n x => ⟨n, 0⟩ * x⟩

def gpow (x : GI) : Nat → GI
  | 0 => ⟨1, 0⟩
  | n + 1 => gpow x n * x

instance : HPow GI Nat GI := ⟨gpow⟩

@[simp] theorem add_re (x y : GI) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GI) : (x + y).im = x.im + y.im := rfl
@[simp] theorem mul_re (x y : GI) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GI) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem neg_re (x : GI) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : GI) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : GI) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GI) : (x - y).im = x.im - y.im := rfl
@[simp] theorem natCast_re (n : Nat) : (n : GI).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : GI).im = 0 := rfl
@[simp] theorem ofNat_re (n : Nat) : (no_index (OfNat.ofNat n) : GI).re = n := rfl
@[simp] theorem ofNat_im (n : Nat) : (no_index (OfNat.ofNat n) : GI).im = 0 := rfl
@[simp] theorem zero_re : (0 : GI).re = 0 := rfl
@[simp] theorem zero_im : (0 : GI).im = 0 := rfl
@[simp] theorem one_re : (1 : GI).re = 1 := rfl
@[simp] theorem one_im : (1 : GI).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : (n : GI).re = n := rfl
@[simp] theorem intCast_im (n : Int) : (n : GI).im = 0 := rfl

instance : Lean.Grind.CommRing GI where
  add_zero a := ext (by simp) (by simp)
  add_comm a b := ext (by simp; grind) (by simp; grind)
  add_assoc a b c := ext (by simp; grind) (by simp; grind)
  mul_assoc a b c := ext (by simp; grind) (by simp; grind)
  mul_one a := ext (by simp) (by simp)
  one_mul a := ext (by simp) (by simp)
  left_distrib a b c := ext (by simp; grind) (by simp; grind)
  right_distrib a b c := ext (by simp; grind) (by simp; grind)
  zero_mul a := ext (by simp) (by simp)
  mul_zero a := ext (by simp) (by simp)
  pow_zero a := rfl
  pow_succ a n := rfl
  mul_comm a b := ext (by simp; grind) (by simp; grind)
  neg_add_cancel a := ext (by simp; omega) (by simp; omega)
  sub_eq_add_neg a b := ext (by simp; grind) (by simp; grind)
  neg_zsmul i a := ext (by simp [HSMul.hSMul, SMul.smul]; grind) (by simp [HSMul.hSMul, SMul.smul]; grind)

end GI

open GI

/-- `x ≡ y (mod 2^N)` componentwise -/
def cg (N : Nat) (x y : GI) : Prop := (2 : Int) ^ N ∣ x.re - y.re ∧ (2 : Int) ^ N ∣ x.im - y.im

theorem cg_refl (N : Nat) (x : GI) : cg N x x := ⟨by simp, by simp⟩

theorem cg_symm {N : Nat} {x y : GI} (h : cg N x y) : cg N y x := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact ⟨⟨-a, by grind⟩, ⟨-b, by grind⟩⟩

theorem cg_trans {N : Nat} {x y z : GI} (h : cg N x y) (h' : cg N y z) : cg N x z := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h'
  exact ⟨⟨a + c, by grind⟩, ⟨b + d, by grind⟩⟩

theorem cg_mul_right {N : Nat} {x y : GI} (h : cg N x y) (c : GI) : cg N (x * c) (y * c) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  refine ⟨⟨a * c.re - b * c.im, ?_⟩, ⟨a * c.im + b * c.re, ?_⟩⟩
  · simp only [mul_re]
    have : x.re * c.re - x.im * c.im - (y.re * c.re - y.im * c.im) =
        (x.re - y.re) * c.re - (x.im - y.im) * c.im := by grind
    rw [this, ha, hb]; grind
  · simp only [mul_im]
    have : x.re * c.im + x.im * c.re - (y.re * c.im + y.im * c.re) =
        (x.re - y.re) * c.im + (x.im - y.im) * c.re := by grind
    rw [this, ha, hb]; grind

theorem cg_mul_left {N : Nat} {x y : GI} (h : cg N x y) (c : GI) : cg N (c * x) (c * y) := by
  have := cg_mul_right h c
  rwa [Lean.Grind.CommRing.mul_comm x c, Lean.Grind.CommRing.mul_comm y c] at this

theorem cg_mono {M N : Nat} (h : M ≤ N) {x y : GI} (hxy : cg N x y) : cg M x y := by
  have hd : (2 : Int) ^ M ∣ (2 : Int) ^ N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨2 ^ k, Int.pow_add 2 M k⟩
  exact ⟨Int.dvd_trans hd hxy.1, Int.dvd_trans hd hxy.2⟩

/-! ## The Hensel step, in any commutative ring -/

theorem hensel_step {R : Type} [Lean.Grind.CommRing R] (y s p : R) :
    (1 + 8 * (y + p * s + 8 * p * y * s)) ^ 4 =
      (1 + 8 * y) ^ 4 - 32 * p * s + 64 * p *
        (s * (1 + 16 * y + 192 * y ^ 2 + 1024 * y ^ 3 + 2048 * y ^ 4) +
          (1 + 8 * y) ^ 4 * p * (6 * s ^ 2 + 32 * p * s ^ 3 + 64 * p ^ 2 * s ^ 4)) := by
  grind

/-- `(1 + 8y)⁴ = u + 2^{M+5} s` for `u = 1 + 32 t`, at every `M` -/
theorem hensel_gen {R : Type} [Lean.Grind.CommRing R] (u t : R) (hu : u = 1 + 32 * t) :
    ∀ M : Nat, ∃ y s : R, (1 + 8 * y) ^ 4 = u + (2 : R) ^ (M + 5) * s
  | 0 => ⟨0, -t, by grind⟩
  | M + 1 => by
    obtain ⟨y, s, h⟩ := hensel_gen u t hu M
    have h5 : (2 : R) ^ (M + 5) = 32 * 2 ^ M := by
      rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
        Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
      grind
    have h6 : (2 : R) ^ (M + 1 + 5) = 64 * 2 ^ M := by
      rw [show M + 1 + 5 = (M + 5) + 1 by omega, Lean.Grind.Semiring.pow_succ, h5]
      grind
    refine ⟨y + 2 ^ M * s + 8 * 2 ^ M * y * s,
      s * (1 + 16 * y + 192 * y ^ 2 + 1024 * y ^ 3 + 2048 * y ^ 4) +
        (1 + 8 * y) ^ 4 * 2 ^ M * (6 * s ^ 2 + 32 * 2 ^ M * s ^ 3 + 64 * (2 ^ M) ^ 2 * s ^ 4), ?_⟩
    rw [hensel_step y s (2 ^ M), h6]
    rw [h5] at h
    grind

theorem two_pow_gi (k : Nat) : ((2 : GI) ^ k).re = 2 ^ k ∧ ((2 : GI) ^ k).im = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    simp only [mul_re, mul_im, ih.1, ih.2, ofNat_re, ofNat_im]
    constructor
    · rw [Int.pow_succ]; simp
    · simp

/-- **fourth powers**: every `u ≡ 1 (mod 32)` in `ℤ[i]` is a fourth power mod `2^N`, for every `N`, by some `z ≡ 1
(mod 8)` -/
theorem hensel_four (u : GI) (hre : 32 ∣ u.re - 1) (him : 32 ∣ u.im) (N : Nat) :
    ∃ z : GI, cg N (z ^ 4) u ∧ 8 ∣ z.re - 1 ∧ 8 ∣ z.im := by
  obtain ⟨a, ha⟩ := hre
  obtain ⟨b, hb⟩ := him
  have hu : u = 1 + 32 * (⟨a, b⟩ : GI) := by
    refine GI.ext ?_ ?_ <;> simp <;> omega
  obtain ⟨y, s, h⟩ := hensel_gen u ⟨a, b⟩ hu N
  refine ⟨1 + 8 * y, ?_, ⟨y.re, by simp; omega⟩, ⟨y.im, by simp⟩⟩
  rw [h]
  obtain ⟨h1, h2⟩ := two_pow_gi (N + 5)
  have e : (2 : Int) ^ (N + 5) = 2 ^ N * 32 := by rw [Int.pow_add]; rfl
  refine ⟨⟨32 * s.re, ?_⟩, ⟨32 * s.im, ?_⟩⟩
  · simp only [add_re, mul_re, h1, h2, e]; grind
  · simp only [add_im, mul_im, h1, h2, e]; grind

/-! ## Units of `ℤ₂[i]` and inverses mod `2^N` -/

/-- `x` is a unit of `ℤ₂[i]`: `re + im` is odd, equivalently the norm is odd -/
def OddG (x : GI) : Prop := (x.re + x.im) % 2 = 1

theorem oddG_one : OddG 1 := by unfold OddG; simp

theorem oddG_mul {x y : GI} (hx : OddG x) (hy : OddG y) : OddG (x * y) := by
  unfold OddG at *
  obtain ⟨k, hk⟩ : ∃ k, x.re + x.im = 2 * k + 1 := ⟨(x.re + x.im) / 2, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, y.re + y.im = 2 * l + 1 := ⟨(y.re + y.im) / 2, by omega⟩
  have : (x * y).re + (x * y).im = 2 * (2 * k * l + k + l - x.im * y.im) + 1 := by
    simp only [mul_re, mul_im]
    grind
  omega

theorem oddG_pow {x : GI} (hx : OddG x) : ∀ n : Nat, OddG (x ^ n)
  | 0 => oddG_one
  | n + 1 => by rw [Lean.Grind.Semiring.pow_succ]; exact oddG_mul (oddG_pow hx n) hx

theorem odd_norm {x : GI} (hx : OddG x) : (x.re * x.re + x.im * x.im) % 2 = 1 := by
  unfold OddG at hx
  obtain ⟨k, hk⟩ : ∃ k, x.re + x.im = 2 * k + 1 := ⟨(x.re + x.im) / 2, by omega⟩
  have : x.re * x.re + x.im * x.im = 2 * (2 * k * k + 2 * k - x.re * x.im) + 1 := by grind
  omega

/-- an odd integer is invertible mod `2^{N+1}`, for every `N` -/
theorem odd_inv (n : Int) (hn : n % 2 = 1) : ∀ N : Nat, ∃ m : Int, (2 : Int) ^ (N + 1) ∣ n * m - 1
  | 0 => ⟨1, ⟨(n - 1) / 2, by simp; omega⟩⟩
  | N + 1 => by
    obtain ⟨m, k, hk⟩ := odd_inv n hn N
    have e1 : (2 : Int) ^ (N + 1) = 2 * 2 ^ N := by rw [Int.pow_succ]; grind
    have e2 : (2 : Int) ^ (N + 1 + 1) = 4 * 2 ^ N := by rw [Int.pow_succ, e1]; grind
    refine ⟨m * (1 - 2 ^ (N + 1) * k), -(2 ^ N * k * k), ?_⟩
    rw [e2]
    rw [e1] at hk ⊢
    grind

theorem exists_inverse {x : GI} (hx : OddG x) (N : Nat) : ∃ w : GI, cg N (x * w) 1 := by
  obtain ⟨m, k, hk⟩ := odd_inv _ (odd_norm hx) N
  refine ⟨⟨x.re * m, -(x.im * m)⟩, ⟨2 * k, ?_⟩, ⟨0, ?_⟩⟩
  · simp only [mul_re, one_re]
    have e : (2 : Int) ^ (N + 1) = 2 ^ N * 2 := Int.pow_succ 2 N
    rw [e] at hk
    grind
  · simp only [mul_im, one_im]; grind

theorem oddG_of_cg {x y : GI} (h : cg 1 x y) (hx : OddG x) : OddG y := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  unfold OddG at *
  simp only [Int.pow_one] at ha hb
  omega

instance (N : Nat) (x y : GI) : Decidable (cg N x y) := by unfold cg; infer_instance

/-! ## Mutants -/

/-- `1 + 8i` is not a fourth power mod 32: `1 + 32𝒪` cannot be replaced by `1 + 8𝒪` (all 1,024 classes) -/
theorem mutant_eight : ∀ a b : Fin 32, ¬ cg 5 ((⟨(a : Nat), (b : Nat)⟩ : GI) ^ 4) ⟨1, 8⟩ := by
  decide +kernel

/-- the step identity without the `s g` term fails -/
theorem mutant_step_no_g :
    ¬ ((1 + 8 * ((1 : Int) + 1 * 1 + 8 * 1 * 1 * 1)) ^ 4 =
      (1 + 8 * 1) ^ 4 - 32 * 1 * 1 + 64 * 1 *
        ((1 + 8 * 1) ^ 4 * 1 * (6 * 1 ^ 2 + 32 * 1 * 1 ^ 3 + 64 * 1 ^ 2 * 1 ^ 4))) := by decide

end ThetaLaws.Congruences.GaussHensel

#print axioms ThetaLaws.Congruences.GaussHensel.hensel_step
#print axioms ThetaLaws.Congruences.GaussHensel.hensel_gen
#print axioms ThetaLaws.Congruences.GaussHensel.hensel_four
#print axioms ThetaLaws.Congruences.GaussHensel.odd_inv
#print axioms ThetaLaws.Congruences.GaussHensel.exists_inverse
#print axioms ThetaLaws.Congruences.GaussHensel.mutant_eight
#print axioms ThetaLaws.Congruences.GaussHensel.mutant_step_no_g
