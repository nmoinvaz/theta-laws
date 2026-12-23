import ThetaLaws.Ternary.Inert261Gen

/-!
# Law (261): the bordered matrix in dimensions

`inert-261.md`, claim 5 of the Statement. `Inert261Gen.bordered` proves `#ker B = #ker Φᵀ · #rad_N(C)`. A subset of
`𝔽₂ⁿ` that holds 0 and is closed under sums has `2^d` elements (`pow2_of_closed`, by induction on `n` with the first
coordinate split: the vectors with first coordinate 1 are empty or a translate of those with 0). `ker Φᵀ` and
`rad_N(C)` are such subsets, so `dimension_form` gives `e₁, e₂` with `#ker Φᵀ = 2^{e₁}`, `#rad_N(C) = 2^{e₂}` and
`#ker B = 2^{e₁ + e₂}`: `dim ker B = dim ker Φᵀ + dim rad_N(C)`, the second summand being the corank of `C|_N`.

Not proved here: that `e₁ = a - v` with `v = rank Φ` (rank-nullity for `Φᵀ`, which needs `|N|·|N^⊥| = 2^k`), so the
page's form `(a - v) + corank(C|_N)` is stated with `dim ker Φᵀ` in the place of `a - v`. The `mutant_*` theorems show that
a set that is not closed (3 elements of `𝔽₂²`) has no power of 2 as its size.
-/

namespace ThetaLaws.Ternary.Inert261Dim

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen

theorem vadd_cons {n : Nat} (b b' : Bool) (v w : Vec n) : vadd (cons b v) (cons b' w) = cons (b ^^ b') (vadd v w) := by
  funext i
  rcases fin_cases i with rfl | ⟨i, rfl⟩ <;> rfl

/-- a set of `𝔽₂ⁿ` that holds 0 and is closed under sums has `2^d` elements -/
theorem pow2_of_closed : ∀ (n : Nat) (p : Vec n → Bool), p (zero n) = true →
    (∀ x y, p x = true → p y = true → p (vadd x y) = true) → ∃ d, cnt n p = 2 ^ d
  | 0, p, h0, _ => ⟨0, by simp [cnt, csum, b2n, h0]⟩
  | n + 1, p, h0, hc => by
    have h00 : p (cons false (zero n)) = true := by rw [← zero_cons]; exact h0
    obtain ⟨d, hd⟩ := pow2_of_closed n (fun v => p (cons false v)) h00 (fun x y hx hy => by
      have := hc _ _ hx hy
      rw [vadd_cons] at this
      exact this)
    have hsplit : cnt (n + 1) p = cnt n (fun v => p (cons false v)) + cnt n (fun v => p (cons true v)) := rfl
    by_cases hex : ∃ w, p (cons true w) = true
    · obtain ⟨w, hw⟩ := hex
      have heq : ∀ v, p (cons true v) = p (cons false (vadd v w)) := by
        intro v
        rw [Bool.eq_iff_iff]
        constructor
        · intro hv
          have := hc _ _ hv hw
          rw [vadd_cons] at this
          exact this
        · intro hv
          have := hc _ _ hv hw
          rw [vadd_cons, vadd_assoc, vadd_self, vadd_zero] at this
          exact this
      have h1 : cnt n (fun v => p (cons true v)) = cnt n (fun v => p (cons false v)) := by
        unfold cnt
        rw [← csum_shift n w (fun v => b2n (p (cons false v)))]
        exact csum_congr n fun v => congrArg b2n (heq v)
      refine ⟨d + 1, ?_⟩
      rw [hsplit, h1, hd, Nat.pow_succ]
      omega
    · have h1 : cnt n (fun v => p (cons true v)) = 0 := by
        unfold cnt
        have : ∀ v, b2n (p (cons true v)) = 0 := fun v => by
          have : p (cons true v) = false := by
            cases h : p (cons true v)
            · rfl
            · exact absurd ⟨v, h⟩ hex
          simp [b2n, this]
        rw [csum_congr n this]
        exact csum_zero n
      exact ⟨d, by rw [hsplit, h1, hd]; rfl⟩

theorem mulv_zero {m n : Nat} (M : Mat m n) : mulv M (zero n) = zero m := by
  funext i
  exact dot_zero_right _

theorem tmulv_zero {m n : Nat} (M : Mat m n) : tmulv M (zero m) = zero n := by
  funext j
  simp only [tmulv, zero, Bool.false_and]
  exact xsum_false m

theorem dot_vadd_eq {n : Nat} (x y z : Vec n) : dot x (vadd y z) = (dot x y ^^ dot x z) := dot_vadd_right y z x

/-- `#ker Φᵀ` is a power of 2 -/
theorem kerT_pow2 {a k : Nat} (Φ : Mat a k) : ∃ e, kerT Φ = 2 ^ e := by
  refine pow2_of_closed a _ ?_ ?_
  · simp [isZ_iff, tmulv_zero]
  · intro x y hx hy
    rw [isZ_iff] at hx hy ⊢
    rw [tmulv_vadd, hx, hy]
    exact vadd_zero _

/-- `#rad_N(C)` is a power of 2 -/
theorem radN_pow2 {a k : Nat} (Φ : Mat a k) (C : Mat k k) : ∃ e, radN Φ C = 2 ^ e := by
  refine pow2_of_closed k _ ?_ ?_
  · rw [inRad_iff]
    refine ⟨mulv_zero Φ, fun y' _ => ?_⟩
    rw [mulv_zero]
    exact dot_zero_right _
  · intro x y hx hy
    rw [inRad_iff] at hx hy ⊢
    refine ⟨?_, fun y' hy' => ?_⟩
    · rw [mulv_vadd, hx.1, hy.1]
      exact vadd_zero _
    · rw [mulv_vadd, dot_vadd_eq, hx.2 y' hy', hy.2 y' hy']
      rfl

/-- `#ker B = 2^{e₁ + e₂}` with `#ker Φᵀ = 2^{e₁}` and `#rad_N(C) = 2^{e₂}`: `dim ker B = dim ker Φᵀ + dim rad_N(C)` -/
theorem dimension_form {a k : Nat} (Φ : Mat a k) (C : Mat k k) :
    ∃ e₁ e₂, kerT Φ = 2 ^ e₁ ∧ radN Φ C = 2 ^ e₂ ∧ kerB Φ C = 2 ^ (e₁ + e₂) := by
  obtain ⟨e₁, h₁⟩ := kerT_pow2 Φ
  obtain ⟨e₂, h₂⟩ := radN_pow2 Φ C
  exact ⟨e₁, e₂, h₁, h₂, by rw [bordered, h₁, h₂, Nat.pow_add]⟩

/-- a set that is not closed under sums: 3 elements of `𝔽₂²` -/
theorem mutant_not_closed : cnt 2 (fun x => !(x 0 && x 1)) = 3 ∧ ∀ d, 3 ≠ 2 ^ d := by
  refine ⟨by decide, fun d => ?_⟩
  rcases d with _ | _ | d
  · decide
  · decide
  · rw [Nat.pow_succ, Nat.pow_succ]
    omega

theorem mutant_not_closed_fails : ∃ x y : Vec 2, (!(x 0 && x 1)) = true ∧ (!(y 0 && y 1)) = true ∧
    (!((vadd x y) 0 && (vadd x y) 1)) = false :=
  ⟨fun i => decide (i.val = 0), fun i => decide (i.val = 1), by decide, by decide, by decide⟩

end ThetaLaws.Ternary.Inert261Dim

#print axioms ThetaLaws.Ternary.Inert261Dim.pow2_of_closed
#print axioms ThetaLaws.Ternary.Inert261Dim.dimension_form
