import ThetaLaws.Ternary.Biquadratic
import ThetaLaws.Ternary.Twists29
import ThetaLaws.Ternary.Twists45
import ThetaLaws.Ternary.RvzF
import ThetaLaws.Ternary.RvzH
import ThetaLaws.Ternary.Descent27
import ThetaLaws.Weights.Basic

/-!
# The hypotheses of the ternary laws can hold

* `eulerCriterion`: Euler's criterion, one of the four cited theorems of `Law26Hyp`, proved from Fermat's little
  theorem.
* `law45_consistent`: `Λ = κ(cls d) Θ(d)²` satisfies `Waldspurger45` and `ModSym45` together, so the modular-symbol
  values agree with Waldspurger's relation and the law (45) theorems are not vacuous.
* `law29_consistent`: `w(1) = 2/3`, `w(d) = J(d) - 2K(d)`, `Λ₊ = c₂ w²/(4(3 - (d/3)))` and
  `Λ₋ = (I - J)²/(4(3 - (n/3)))` satisfy `Waldspurger29`, `Step1w` and `ModSym29` together.
* `theoremF_model`: an `FHyp` over `ℚ`, with Theorem F's value.
* `lemmaH_even_model`, `lemmaH_odd_model`, `lemmaH_vanish_model`: the hypotheses of Lemma H over `ℚ`, with a
  one-term or two-term sum, `L_h = id`, and `i = 1`, `c = -1` in the odd case.
* `places27`, `bsd27Odd`, `bsd27Even`, `bsd27Zero`, `law27_consistent`: the inputs of (27) at `p` and `∞` for
  any `(2/p)` and `τ`, and the cited theorems at `τ = −1` and in both cases at `τ = 1`. `Descent27.Local`
  describes `ℤ₂` and `ℤ₃`, which core Lean does not construct.
-/

namespace ThetaLaws.Ternary.Models

open Lean.Grind ThetaLaws.Ternary

/-! ## Euler's criterion -/

theorem pow_sub_pow_dvd (x y : Int) : ∀ k : Nat, (x - y) ∣ x ^ k - y ^ k
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    have e : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + y ^ k * (x - y) := by
      rw [Int.pow_succ, Int.pow_succ]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_trans (pow_sub_pow_dvd x y k) (Int.dvd_mul_left x _)) (Int.dvd_mul_left _ _)

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int} (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases hp.dvd_mul h with h | h
  · exact Or.inl (Int.ofNat_dvd_left.mpr h)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h)

/-- **Euler's criterion**, from Fermat's little theorem: `x^{(p-1)/2} ≡ ±1 (mod p)` -/
theorem eulerCriterion : EulerCriterion := by
  intro p x hp hodd hx
  have hp2 := hp.1
  obtain ⟨y, hy⟩ : ∃ y : Nat, (y : Int) = x % p := ⟨(x % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have hxy : (p : Int) ∣ x - y := ⟨x / p, by have := Int.mul_ediv_add_emod x p; rw [← hy] at this; grind⟩
  have hyp : ¬ p ∣ y := by
    intro h; apply hx
    have := Int.dvd_add hxy (Int.ofNat_dvd.mpr h)
    simpa using this
  have hf := ThetaLaws.Weights.fermat (p := p) (x := y) hp hyp
  have hk : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
  -- `Z = y^k` has `Z² ≡ 1`
  have hZ : (p : Int) ∣ ((y : Int) ^ ((p - 1) / 2) - 1) * ((y : Int) ^ ((p - 1) / 2) + 1) := by
    have e : ((y : Int) ^ ((p - 1) / 2) - 1) * ((y : Int) ^ ((p - 1) / 2) + 1) = (y : Int) ^ (p - 1) - 1 := by
      rw [← hk, Int.pow_add]; grind
    rw [e]
    have h1 : ((y ^ (p - 1) : Nat) : Int) % p = 1 := by rw [← Int.natCast_emod, hf]; rfl
    have := Int.mul_ediv_add_emod ((y ^ (p - 1) : Nat) : Int) p
    rw [h1, Int.natCast_pow] at this
    exact ⟨(y : Int) ^ (p - 1) / p, by grind⟩
  have hd := pow_sub_pow_dvd x y ((p - 1) / 2)
  rcases prime_dvd_mul_int hp hZ with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    have := Int.dvd_add (Int.dvd_trans hxy hd) h
    rwa [show x ^ ((p - 1) / 2) - (y : Int) ^ ((p - 1) / 2) + ((y : Int) ^ ((p - 1) / 2) - 1) =
      x ^ ((p - 1) / 2) - 1 by grind] at this
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have := Int.dvd_add (Int.dvd_trans hxy hd) h
    rwa [show x ^ ((p - 1) / 2) - (y : Int) ^ ((p - 1) / 2) + ((y : Int) ^ ((p - 1) / 2) + 1) =
      x ^ ((p - 1) / 2) - -1 by grind] at this

/-! ## Law (45) -/

/-- `Λ(d) = κ(cls d) Θ(d)²` -/
def Λ45 (d : Nat) : Rat := kappaC (cls d) * (Θ d : Rat) ^ 2

theorem waldspurger45_model : Waldspurger45 Λ45 := by
  intro n₁ n₂ _ _ _ _ _ _ hc
  simp only [Λ45, hc]; grind

theorem modSym45_model : ModSym45 Λ45 := by
  intro row hrow
  obtain ⟨-, -, -, h4, -, h6⟩ := table45_row hrow
  simp only [Λ45]; rw [h4, h6]

/-- **The hypotheses of law (45) hold together** -/
theorem law45_consistent : ∃ Λ : Nat → Rat, Waldspurger45 Λ ∧ ModSym45 Λ :=
  ⟨Λ45, waldspurger45_model, modSym45_model⟩

/-! ## Law (29) -/

/-- `w(1) = 2/3` and `w(d) = J(d) - 2K(d)` -/
def w29 (d : Nat) : Rat := if d = 1 then 2 / 3 else ((J d - 2 * K d : Int) : Rat)

/-- `Λ₊(d) = c₂ w(d)²/(4(3 - (d/3)))` -/
def Λp29 (d : Nat) : Rat := ((c2 d : Int) : Rat) * w29 d ^ 2 / (4 * ((3 - leg3 d : Int) : Rat))

/-- `Λ₋(n) = (I(n) - J(n))²/(4(3 - (n/3)))` -/
def Λm29 (n : Nat) : Rat := ((I n - J n : Int) : Rat) ^ 2 / (4 * ((3 - leg3 n : Int) : Rat))

theorem odd_oddPart {d : Nat} (h : d % 2 = 1) : oddPart d = d := by unfold oddPart; simp [show d % 2 ≠ 0 by omega]

theorem waldspurger29_model : Waldspurger29 Λp29 Λm29 w29 := by
  refine ⟨fun n₁ n₂ _ _ h1 h2 _ _ hc => ?_, fun n₁ n₂ _ _ _ _ _ _ _ _ hc => ?_⟩
  · obtain ⟨-, e2, e3⟩ := cls29_eq hc
    rw [odd_oddPart (by omega), odd_oddPart (by omega)] at e2
    have hl : leg3 n₁ = leg3 n₂ := by unfold leg3; rw [e3]
    have hc2 : c2 n₁ = c2 n₂ := by unfold c2; rw [e2]
    simp only [Λp29, hl, hc2]; grind
  · obtain ⟨-, -, e3⟩ := cls29_eq hc
    have hl : leg3 n₁ = leg3 n₂ := by unfold leg3; rw [e3]
    simp only [Λm29, hl]; grind

theorem step1w_model : Step1w w29 :=
  ⟨rfl, fun d _ _ h1 => by simp [w29, show d ≠ 1 by omega]⟩

/-- `Λ₊` and `Λ₋` with the counts over the boxes of `n ≤ 86` -/
def Λp29b (d : Nat) : Rat :=
  ((c2 d : Int) : Rat) * (if d = 1 then 2 / 3 else ((cntBox Jform d 9 4 3 - 2 * cntBox Kform d 9 3 2 : Int) : Rat)) ^ 2
    / (4 * ((3 - leg3 d : Int) : Rat))
def Λm29b (n : Nat) : Rat :=
  ((cntBox Iform n 9 9 1 - cntBox Jform n 9 4 3 : Int) : Rat) ^ 2 / (4 * ((3 - leg3 n : Int) : Rat))

theorem Λp29_box {d : Nat} (hd : d ≤ 86) : Λp29 d = Λp29b d := by
  simp only [Λp29, Λp29b, w29, ← J_box' hd, ← K_box' hd]

theorem Λm29_box {n : Nat} (hn : n ≤ 86) : Λm29 n = Λm29b n := by
  simp only [Λm29, Λm29b, ← I_box hn, ← J_box' hn]

theorem tables29_box :
    table29a.all (fun row => decide (row.1 ≤ 86) && Λp29b row.1 == row.2.2) ∧
      table29b.all (fun row => decide (row.1 ≤ 86) && Λm29b row.1 == row.2.2 / 2) := by
  decide +kernel

theorem modSym29_model : ModSym29 Λp29 Λm29 := by
  refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
  · have h := List.all_eq_true.1 tables29_box.1 row hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [Λp29_box h.1]; exact h.2
  · have h := List.all_eq_true.1 tables29_box.2 row hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [Λm29_box h.1]; exact h.2

/-- **The hypotheses of law (29) hold together** -/
theorem law29_consistent : ∃ Λp Λm w : Nat → Rat, Waldspurger29 Λp Λm w ∧ Step1w w ∧ ModSym29 Λp Λm :=
  ⟨Λp29, Λm29, w29, waldspurger29_model, step1w_model, modSym29_model⟩

/-! ## Theorem F -/

/-- an `FHyp` over `ℚ` at `p = 1`, `A = D' = w = 1`, `Sθ = -4` -/
def fhyp : Rvz.FHyp Rat 1 1 1 1 (-4) where
  pi := 1
  s2y := 1
  sD := 1
  sD' := 1
  T := -4
  Φp := 1
  fact := 2
  hpi := by grind
  hsD := by grind
  hsD' := by grind
  hD' := by grind
  hfact := by grind
  star := by grind
  step3 := by grind

/-- **Theorem F holds in the model**, with `κ = 1` and `L = -4` -/
theorem theoremF_model :
    (-4 : Rat) = 4 * fhyp.pi * fhyp.s2y / (1 * fhyp.sD * fhyp.fact * 1) * (fhyp.pi * fhyp.sD' / (2 * 1)) ^ 1 * fhyp.T :=
  Rvz.theoremF fhyp (by grind) (by grind) (by grind) (by grind)

/-! ## Lemma H -/

/-- **Lemma H, `p = 4`, in a model**: `Σ` of one term, `π = 1`, `y = 2`, `s = 2`, `h! = 2`, `L_h = id`; then
`θ_{(4)} = 8` and `∂² f = 1/8` -/
theorem lemmaH_even_model : (8 : Rat) = (-8) ^ 2 * (1 / 8) :=
  Rvz.lemmaH_even (fun f : Unit → Rat => f ()) (fun _ _ => rfl) (pi := 1) (y := 2) (s := 2) (fh := 2)
    (fun _ => 1) (fun _ => 1) (fun x => (-4) ^ 2 * 2 * (x * x)) (fun t => t)
    (by grind) (by grind) (by grind) (fun _ => rfl) (by grind)

/-- **Lemma H, `p = 3`, in a model**: as above with `h! = 1`, `i = 1` and `c = -1`; then `θ_{(3)} = 8` and
`∂ η³ = -1/2` -/
theorem lemmaH_odd_model : (8 : Rat) = 2 * (-8) ^ 1 * (-1 / 2) :=
  Rvz.lemmaH_odd (fun f : Unit → Rat => f ()) (fun _ _ => rfl) (pi := 1) (y := 2) (s := 2) (fh := 1) (i := 1)
    (c := -1) (fun _ => 1) (fun _ => 1) (fun x => 2 * (-4) ^ 1 * 1 * x * (x * x)) (fun t => t)
    (by grind) (by grind) (by grind) (by grind) (by grind) (fun _ => rfl) (by grind)

/-- **Lemma H's zeros, in a model**: `n = ±1` on `Bool`, `H(x) = x` odd, `e = 1` -/
theorem lemmaH_vanish_model :
    (fun f : Bool → Rat => f true + f false) (fun j => (fun x => x) ((if j then 1 else -1) * 1) * 1) = 0 :=
  Rvz.lemmaH_vanish (fun f : Bool → Rat => f true + f false) (fun _ _ => by grind) not
    (fun _ => by simp only [Bool.not_true, Bool.not_false]; grind) (ε := -1) (δ := 1)
    (fun j => if j then 1 else -1) (fun _ => 1) (fun x => x) (fun j => by cases j <;> grind) (fun _ => by grind)
    (fun _ => by grind) (by grind)

/-! ## (27) -/

/-- the images at `p` and `∞` as `Places`, for any `(2/p)` and `τ` -/
def places27 (leg2 tau : Bool) : Descent27.Places where
  leg2 := leg2
  tau := tau
  atP _ d := Descent27.imgP leg2 tau d = true
  atInf hat d := Descent27.imgR hat d = true
  atP_iff _ _ := Iff.rfl
  atInf_iff _ _ := Iff.rfl

/-- `τ = −1`: `Sel₂(E') = ⟨T⟩`, `Ш(E')` trivial, `M'_p = 1` -/
def bsd27Odd : Descent27.Bsd27 false where
  sel2 := 1
  rank := 0
  sha2 := 0
  img := 1
  seq := by decide
  img_pos := by decide
  img_le := by decide
  desc := rfl
  L0 := False
  sha := 1
  M := 1
  cw _ := rfl
  bt _ _ h := h
  bf _ := by decide
  m0 h := h.elim
  sha_even _ := by decide

/-- `τ = 1` and `L(E', 1) ≠ 0`: `dim Sel₂(E') = 3`, `Ш(E') ≅ (ℤ/2)²`, `M'_p = 2` -/
def bsd27Even : Descent27.Bsd27 true where
  sel2 := 3
  rank := 0
  sha2 := 2
  img := 2
  seq := by decide
  img_pos := by decide
  img_le := by decide
  desc := rfl
  L0 := False
  sha := 4
  M := 2
  cw _ := rfl
  bt _ h := absurd h (by decide)
  bf _ := by decide
  m0 h := h.elim
  sha_even _ := by decide

/-- `τ = 1` and `L(E', 1) = 0`: rank 2, `M'_p = 0` -/
def bsd27Zero : Descent27.Bsd27 true where
  sel2 := 3
  rank := 2
  sha2 := 0
  img := 2
  seq := by decide
  img_pos := by decide
  img_le := by decide
  desc := rfl
  L0 := True
  sha := 0
  M := 0
  cw h := absurd trivial h
  bt h := absurd h (by decide)
  bf h := absurd trivial h
  m0 _ := rfl
  sha_even h := absurd trivial h

/-- both answers of the first line of (27) occur -/
theorem law27_consistent : bsd27Odd.M % 2 = 1 ∧ bsd27Even.M % 2 = 0 ∧ bsd27Zero.M = 0 ∧
    (places27 true false).tau = false ∧ (places27 false true).tau = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end ThetaLaws.Ternary.Models
