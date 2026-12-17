/-!
# Finite sums over boxes

Core Lean has no finite sums over integer ranges, so this file defines `Σ_{x=1}^{B}` and `Σ_{x=-B}^{B}` by
recursion and proves the few facts the counts need: linearity, sums of a function that vanishes or is
supported at one point, and the fold of an even function onto `x ≥ 1`.
-/

namespace ThetaLaws.Ternary

/-- `Σ_{x=1}^{B} g x` -/
def sumP (g : Int → Int) : Nat → Int
  | 0 => 0
  | B + 1 => sumP g B + g ((B : Int) + 1)

/-- `Σ_{x=-B}^{B} g x` -/
def sumZ (g : Int → Int) : Nat → Int
  | 0 => g 0
  | B + 1 => sumZ g B + g ((B : Int) + 1) + g (-((B : Int) + 1))

/-- `1` if `b` holds, else `0` -/
def ind (b : Prop) [Decidable b] : Int := if b then 1 else 0

theorem sumP_congr {f g : Int → Int} {B : Nat} (h : ∀ x : Int, 1 ≤ x → x ≤ B → f x = g x) :
    sumP f B = sumP g B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [sumP]
    rw [ih (fun x h1 h2 => h x h1 (by omega)), h _ (by omega) (by omega)]

theorem sumZ_congr {f g : Int → Int} {B : Nat} (h : ∀ x : Int, -B ≤ x → x ≤ B → f x = g x) :
    sumZ f B = sumZ g B := by
  induction B with
  | zero => simp only [sumZ]; exact h 0 (by omega) (by omega)
  | succ B ih =>
    simp only [sumZ]
    rw [ih (fun x h1 h2 => h x (by omega) (by omega)), h _ (by omega) (by omega), h _ (by omega) (by omega)]

theorem sumP_add (f g : Int → Int) (B : Nat) :
    sumP (fun x => f x + g x) B = sumP f B + sumP g B := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [sumP, ih]; omega

theorem sumP_mul (c : Int) (f : Int → Int) (B : Nat) :
    sumP (fun x => c * f x) B = c * sumP f B := by
  induction B with
  | zero => simp [sumP]
  | succ B ih => simp only [sumP, ih, Int.mul_add]

theorem sumP_zero {f : Int → Int} {B : Nat} (h : ∀ x : Int, 1 ≤ x → x ≤ B → f x = 0) : sumP f B = 0 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [sumP]
    rw [ih (fun x a b => h x a (by omega)), h _ (by omega) (by omega)]; rfl

/-- a sum with one nonzero term `c` at `x₀` -/
theorem sumP_single {f : Int → Int} {B : Nat} (x₀ c : Int) (h1 : 1 ≤ x₀) (h2 : x₀ ≤ B)
    (h : ∀ x : Int, 1 ≤ x → x ≤ B → f x = if x = x₀ then c else 0) : sumP f B = c := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [sumP]
    by_cases hx : x₀ = (B : Int) + 1
    · have h0 : sumP f B = 0 := sumP_zero fun x a b => by
        rw [h x a (by omega)]; simp [show x ≠ x₀ by omega]
      rw [h0, h _ (by omega) (by omega)]; simp [hx]
    · rw [ih (by omega) (fun x a b => h x a (by omega)), h _ (by omega) (by omega)]
      simp [show (B : Int) + 1 ≠ x₀ by omega]

/-- an even function folds onto `x ≥ 1`: `Σ_{-B}^{B} g = g 0 + 2 Σ_{1}^{B} g` -/
theorem sumZ_even {g : Int → Int} (hg : ∀ x, g (-x) = g x) (B : Nat) : sumZ g B = g 0 + 2 * sumP g B := by
  induction B with
  | zero => simp [sumZ, sumP]
  | succ B ih => simp only [sumZ, sumP, ih, hg]; omega

theorem sumZ_zero {g : Int → Int} {B : Nat} (h : ∀ x : Int, x.natAbs ≤ B → g x = 0) : sumZ g B = 0 := by
  induction B with
  | zero => simp only [sumZ]; exact h 0 (by simp)
  | succ B ih =>
    simp only [sumZ]
    rw [ih (fun x hx => h x (by omega)), h _ (by omega), h _ (by omega)]; rfl

/-- a sum over `[-B, B]` of a function that vanishes outside `[-B₀, B₀]` is the sum over `[-B₀, B₀]` -/
theorem sumZ_shrink {g : Int → Int} {B₀ B : Nat} (hB : B₀ ≤ B) (h : ∀ x : Int, B₀ < x.natAbs → g x = 0) :
    sumZ g B = sumZ g B₀ := by
  induction B with
  | zero => have : B₀ = 0 := by omega
            rw [this]
  | succ B ih =>
    rcases (by omega : B₀ = B + 1 ∨ B₀ ≤ B) with e | e
    · rw [e]
    · simp only [sumZ]
      rw [ih e, h _ (by omega), h _ (by omega)]; omega

theorem sumZ_congr' {f g : Int → Int} {B : Nat} (h : ∀ x : Int, f x = g x) : sumZ f B = sumZ g B :=
  sumZ_congr fun x _ _ => h x

/-- the sum over `[-B, B]` is unchanged by `x ↦ -x` -/
theorem sumZ_neg (g : Int → Int) (B : Nat) : sumZ (fun x => g (-x)) B = sumZ g B := by
  induction B with
  | zero => simp [sumZ]
  | succ B ih => simp only [sumZ, ih, Int.neg_neg]; omega

end ThetaLaws.Ternary
