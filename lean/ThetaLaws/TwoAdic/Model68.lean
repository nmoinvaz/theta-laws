import ThetaLaws.TwoAdic.Law68
import ThetaLaws.TwoAdic.Model11

/-!
# The hypotheses of (68) can hold

At two primes with chosen bits, both Selmer matrices of `schaefer` have one kernel size, checked by `decide`. So each
line of (68) has a `Lemma11Setting`, a `Twist`, `lemma3` and `Cited` in its domain, every line but the third with both
answers.
-/

namespace ThetaLaws.TwoAdic

deriving instance DecidableEq for Case7

/-- two primes with bits `e₀`, `e₁` (`a, b, a', b'`) and symbols `c₀₁`, `c₁₀` -/
def bits7Two (e0 e1 : List Bool) (c01 c10 : Bool)
    (h : (c01 ^^ c10) = ((getK e0 0 && getK e1 0) ^^ (getK e0 2 && getK e1 2))) : Bits7 :=
  { k := 2, e := fun j i => if i = 0 then getK e0 j else getK e1 j, c := fun i _ => if i = 0 then c01 else c10,
    recip := by
      intro i j hi hj hne
      rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
        rw [Bool.xor_comm, h, Bool.and_comm (getK e1 0), Bool.and_comm (getK e1 2)] }

/-- a setting from a case, two-prime bits with the case's sums, and both kernels of size `2ⁿ` -/
def setting2 (c : Case7) (hc : c ∈ cases7) (β : Bits7) (hS : β.sums = c.S) (n : Nat)
    (h0 : c.selN β c.t 0 = 2 ^ n) (h1 : c.selN β c.t 1 = 2 ^ n) : Lemma11Setting :=
  { c := c, hc := hc, β := β, hS := hS, sel := fun _ => n, selDim := 2 * n, split := by omega,
    schaefer := by
      intro iso hi
      match iso, hi with
      | 0, _ => exact h0.symm
      | 1, _ => exact h1.symm }

def case83 (S : List Bool) : Case7 := { law := 83, u := "1", k3odd := true, t := "zero", s := "m", bd := [], S := S, dl := 0 }

def case84 (S : List Bool) : Case7 := { law := 84, u := "1", k3odd := false, t := "zero", s := "a0", bd := [], S := S, dl := 0 }

/-- first line: `p ≡ 3` (`a = 1`), `q ≡ 1`, with `c₀₁ = c₁₀ = b` -/
def beta1 (b : Bool) : Bits7 := bits7Two [true, false, false, false] [false, false, false, false] b b (by cases b <;> rfl)

/-- second line: `p ≡ q ≡ 3`, `λ_p ≡ −1` at `z₇` and `λ_q ≡ −1` at `z̄₇` -/
def beta2 (b : Bool) : Bits7 := bits7Two [true, false, false, false] [false, false, true, false] b b (by cases b <;> rfl)

/-- third line: `p ≡ q ≡ 3`, both `λ ≡ −1` at `z₇` -/
def beta3 : Bits7 := bits7Two [true, false, false, false] [true, false, false, false] false true rfl

/-- fourth line: `p ≡ q ≡ 1`, `λ_p ≡ λ_q ≡ −1 (mod 4)` where `b` -/
def beta4 (b : Bool) : Bits7 := bits7Two [b, false, b, false] [b, false, b, false] false false (by cases b <;> rfl)

theorem beta4_sums (b : Bool) : (beta4 b).sums = [false, false, false, false] := by cases b <;> decide +kernel

theorem beta1_sums (b : Bool) : (beta1 b).sums = [true, false, false, false] := by cases b <;> decide +kernel
theorem beta2_sums (b : Bool) : (beta2 b).sums = [true, false, true, false] := by cases b <;> decide +kernel
theorem beta3_sums : beta3.sums = [false, false, false, false] := by decide +kernel

theorem mem83 : case83 [true, false, false, false] ∈ cases7 := by decide +kernel
theorem mem84a : case84 [true, false, true, false] ∈ cases7 := by decide +kernel
theorem mem84b : case84 [false, false, false, false] ∈ cases7 := by decide +kernel

/-- the kernel sizes at both `iso`: `2` where `det M = 1`, `4` or `8` where `det M = 0`, as `M` has corank 1 or 2 -/
theorem sel_values :
    ((case83 [true, false, false, false]).selN (beta1 true) "zero" 0 = 2 ∧
      (case83 [true, false, false, false]).selN (beta1 true) "zero" 1 = 2) ∧
    ((case83 [true, false, false, false]).selN (beta1 false) "zero" 0 = 4 ∧
      (case83 [true, false, false, false]).selN (beta1 false) "zero" 1 = 4) ∧
    ((case84 [true, false, true, false]).selN (beta2 true) "zero" 0 = 2 ∧
      (case84 [true, false, true, false]).selN (beta2 true) "zero" 1 = 2) ∧
    ((case84 [true, false, true, false]).selN (beta2 false) "zero" 0 = 4 ∧
      (case84 [true, false, true, false]).selN (beta2 false) "zero" 1 = 4) ∧
    ((case84 [false, false, false, false]).selN beta3 "zero" 0 = 4 ∧
      (case84 [false, false, false, false]).selN beta3 "zero" 1 = 4) ∧
    ((case84 [false, false, false, false]).selN (beta4 true) "zero" 0 = 2 ∧
      (case84 [false, false, false, false]).selN (beta4 true) "zero" 1 = 2) ∧
    ((case84 [false, false, false, false]).selN (beta4 false) "zero" 0 = 8 ∧
      (case84 [false, false, false, false]).selN (beta4 false) "zero" 1 = 8) := by
  decide +kernel

/-- **The first line of (68) has a model with each answer** -/
theorem law68_first_consistent (f : Int) (b : Bool) : ∃ (x : Lemma11Setting) (t : Twist),
    x.c.law = 83 ∧ x.β.k = 2 ∧ x.β.ev (vec7 "m") 0 = true ∧ x.β.ev (vec7 "m") 1 = false ∧
      x.selDim = 2 + 2 * t.rho ∧ Cited t f ∧ x.β.c 1 0 = b := by
  have hm : ∀ b, (beta1 b).ev (vec7 "m") 0 = true ∧ (beta1 b).ev (vec7 "m") 1 = false := by
    intro b; cases b <;> decide
  cases b
  · exact ⟨setting2 _ mem83 (beta1 false) (beta1_sums false) 2 sel_values.2.1.1 sel_values.2.1.2, twistAt 1 f,
      rfl, rfl, (hm false).1, (hm false).2, rfl, cited_twistAt 1 f, rfl⟩
  · exact ⟨setting2 _ mem83 (beta1 true) (beta1_sums true) 1 sel_values.1.1 sel_values.1.2, twistAt 0 f,
      rfl, rfl, (hm true).1, (hm true).2, rfl, cited_twistAt 0 f, rfl⟩

/-- **The second line of (68) has a model with each answer** -/
theorem law68_second_consistent (f : Int) (b : Bool) : ∃ (x : Lemma11Setting) (t : Twist),
    x.c.law = 84 ∧ x.β.k = 2 ∧ (x.β.e 0 0 ^^ x.β.e 0 1) = true ∧ (x.β.e 2 0 ^^ x.β.e 2 1) = true ∧
      x.selDim = 2 + 2 * t.rho ∧ Cited t f ∧ x.β.c 1 0 = b := by
  cases b
  · exact ⟨setting2 _ mem84a (beta2 false) (beta2_sums false) 2 sel_values.2.2.2.1.1 sel_values.2.2.2.1.2, twistAt 1 f,
      rfl, rfl, rfl, rfl, rfl, cited_twistAt 1 f, rfl⟩
  · exact ⟨setting2 _ mem84a (beta2 true) (beta2_sums true) 1 sel_values.2.2.1.1 sel_values.2.2.1.2, twistAt 0 f,
      rfl, rfl, rfl, rfl, rfl, cited_twistAt 0 f, rfl⟩

/-- **The third line of (68) has a model** -/
theorem law68_third_consistent (f : Int) : ∃ (x : Lemma11Setting) (t : Twist),
    x.c.law = 84 ∧ x.β.k = 2 ∧ x.β.ev (vec7 "m") 0 = true ∧ x.β.ev (vec7 "m") 1 = true ∧
      (x.β.e 0 0 ^^ x.β.e 0 1) = false ∧ (x.β.e 2 0 ^^ x.β.e 2 1) = false ∧ x.selDim = 2 + 2 * t.rho ∧
      Cited t f :=
  have hm : beta3.ev (vec7 "m") 0 = true ∧ beta3.ev (vec7 "m") 1 = true := by decide
  ⟨setting2 _ mem84b beta3 beta3_sums 2 sel_values.2.2.2.2.1.1 sel_values.2.2.2.2.1.2, twistAt 1 f,
    rfl, rfl, hm.1, hm.2, rfl, rfl, rfl, cited_twistAt 1 f⟩

/-- **The fourth line of (68) has a model with each answer** -/
theorem law68_fourth_consistent (f : Int) (b : Bool) : ∃ (x : Lemma11Setting) (t : Twist),
    x.c.law = 84 ∧ x.β.k = 2 ∧ x.β.ev (vec7 "m") 0 = false ∧ x.β.ev (vec7 "m") 1 = false ∧
      (x.β.e 0 0 ^^ x.β.e 0 1) = false ∧ x.selDim = 2 + 2 * t.rho ∧ Cited t f ∧ x.β.e 0 0 = b := by
  have hm : ∀ b, (beta4 b).ev (vec7 "m") 0 = false ∧ (beta4 b).ev (vec7 "m") 1 = false ∧
      ((beta4 b).e 0 0 ^^ (beta4 b).e 0 1) = false ∧ (beta4 b).e 0 0 = b := by
    intro b; cases b <;> decide
  cases b
  · exact ⟨setting2 _ mem84b (beta4 false) (beta4_sums false) 3 sel_values.2.2.2.2.2.2.1 sel_values.2.2.2.2.2.2.2,
      twistAt 2 f, rfl, rfl, (hm false).1, (hm false).2.1, (hm false).2.2.1, rfl, cited_twistAt 2 f, (hm false).2.2.2⟩
  · exact ⟨setting2 _ mem84b (beta4 true) (beta4_sums true) 1 sel_values.2.2.2.2.2.1.1 sel_values.2.2.2.2.2.1.2,
      twistAt 0 f, rfl, rfl, (hm true).1, (hm true).2.1, (hm true).2.2.1, rfl, cited_twistAt 0 f, (hm true).2.2.2⟩

/-- control: `(λ_q/𝔭)` in place of `(λ_p/𝔮)` in the first line fails where `c₀₁ ≠ c₁₀`, which reciprocity allows -/
theorem law68_first_control : ∃ c01 c10 : Bool, ((true && false) ^^ (true && c10) ^^ (false && c01)) ≠ c01 :=
  ⟨false, true, by decide⟩

/-- control: without `π_𝔫 ≡ 1`, the third line's determinant can be 1 -/
theorem law68_third_control : ∃ a0 a1 b0 b1 c01 c10 : Bool, (a0 ^^ b0) = true ∧ (a1 ^^ b1) = true ∧
    (c01 ^^ c10) = ((a0 && a1) ^^ (b0 && b1)) ∧ ((a0 && a1) ^^ (a0 && c10) ^^ (a1 && c01)) = true :=
  ⟨true, false, false, true, true, true, by decide⟩

end ThetaLaws.TwoAdic
