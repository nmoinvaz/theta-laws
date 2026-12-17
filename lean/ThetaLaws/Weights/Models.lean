import ThetaLaws.Weights.TwoAdic
import ThetaLaws.Weights.TwoAdicSeq
import ThetaLaws.Weights.PAdic
import ThetaLaws.Weights.InertP
import ThetaLaws.Weights.Law156

/-!
# The hypotheses of the weights laws can hold

Each structure that stands for a cited theorem has a model in a ring where it says something, with the other
premises of the laws that use it:

* `htTwist`: `HidaTilouineTwistIE ℤ ℕ` with `c = 1`, `Y λ = 2^|S|` and `Yt λ = 3 ⋅ 2^|S|`, so `v(Y) = |S|` exactly and
  the congruence of Lemma 2 (b) is sharp; it serves `theorem1` and `delta_one`.
* `htSeq`: `HidaTilouineSeqIE ℤ ℕ` with constant moments.
* `twoDVR_int` with `theorem2b_consistent` and `law152_consistent`: `ℤ` is a `TwoDVR`, with `c C₀ = 1`,
  `P ∈ 𝒞`, `Z₀` odd, and for (152) `4 ∣ ∇Z` and `16 ∣ ∇³Z₀`.
* `katz9` with `law148_consistent`, `law142_consistent`, `law138_consistent`: a `KatzMeasure` over `ℤ/9` at `p = 3`,
  where 2 is a unit and `p` is not, with every premise of (148), (142) and the step of (138).
* `katz9three`, `law139_consistent`: the measure `Y = 3` over `ℤ/9`, with every premise of (139) at `a = 1`,
  `α = 3`, `ᾱ = 4` and `X_{p-1} = 3`.
* `setting5`: the `InertP.Setting` at `p = 5`, `n = 8`, `M = 3`.
* `law156_odd_consistent`, `law156_even_consistent`: the premises of (156) over `ℤ`, with `S = ℤ`. In the first,
  `Z_j = (-1)^j (1 + 2j)`, `∇² Z_0 = 12`; `law156_period_four` shows that there the level of `∇^ℓ Z_0` has
  period 4 and not 2 in `ℓ`, so the period 2 seen with one prime does not follow from the premises.
-/

namespace ThetaLaws.Weights.Models

open Lean.Grind ThetaLaws.Weights ThetaLaws.Weights.TwoAdic ThetaLaws.Weights.TwoAdicSeq ThetaLaws.Weights.PAdic

theorem dv_two_pow (l : Nat) : Dv (2 : Int) l (2 ^ l) := ⟨1, by simp⟩

/-- **Hida–Tilouine, with the twist**: `Y λ = 2^|S|`, `Yt λ = 3 ⋅ 2^|S|`, no smaller terms, `c = 1` -/
def htTwist : HidaTilouineTwistIE Int Nat where
  size := id
  Y := fun l => 2 ^ l
  terms := fun _ => []
  term_size := fun _ _ h => absurd h (List.not_mem_nil)
  term_coef := fun _ _ h => absurd h (List.not_mem_nil)
  sum := fun l => by simpa using dv_two_pow l
  c := 1
  Yt := fun l => 3 * 2 ^ l
  tterms := fun _ => []
  tterm_size := fun _ _ h => absurd h (List.not_mem_nil)
  tterm_a := fun _ _ h => absurd h (List.not_mem_nil)
  tterm_a' := fun _ _ h => absurd h (List.not_mem_nil)
  tterm_diff := fun _ _ h => absurd h (List.not_mem_nil)
  tsum := fun l => ⟨1, by simp only [id, List.map_nil, List.sum_nil, Int.add_zero, Int.pow_succ]; omega⟩

/-- the model is sharp: `Y λ` is not divisible by `2^(|S| + 1)` -/
theorem htTwist_sharp (l : Nat) : ¬ Dv (2 : Int) (htTwist.size l + 1) (htTwist.Y l) := by
  intro ⟨y, hy⟩
  simp only [htTwist, id, Int.pow_succ] at hy
  have hx : (2 : Int) ^ l ≠ 0 := by have := Int.pow_pos (m := l) (by decide : (0 : Int) < 2); omega
  have h := Int.eq_of_mul_eq_mul_left hx (show (2 : Int) ^ l * 1 = 2 ^ l * (2 * y) by
    rw [Int.mul_one, ← Int.mul_assoc]; exact hy)
  omega

/-- **Hida–Tilouine, the moments**: constant moments, no smaller terms -/
def htSeq : HidaTilouineSeqIE Int Nat where
  size := id
  M := fun _ _ => 1
  mom := fun _ _ => 1
  mom_dv := fun _ i j => by
    match i with
    | 0 => exact Dv.zero_exp _
    | i + 1 => rw [nab_const]; exact Dv.zero _
  terms := fun _ => []
  term_size := fun _ _ h => absurd h (List.not_mem_nil)
  eq := fun _ _ => by simp

/-- `ℤ` is a `TwoDVR`: 2 is prime and `ℤ` has no 2-torsion -/
theorem twoDVR_int : TwoDVR Int where
  prime := by
    intro x y ⟨z, hz⟩
    have hm := Int.mul_emod x y 2
    simp only [Int.pow_one] at hz
    rcases Int.emod_two_eq x with hx | hx
    · exact Or.inl ⟨x / 2, by simp only [Int.pow_one]; omega⟩
    · rcases Int.emod_two_eq y with hy | hy
      · exact Or.inr ⟨y / 2, by simp only [Int.pow_one]; omega⟩
      · rw [hx, hy] at hm; omega
  cancel := by intro x h; omega

/-- **The premises of Theorem 2 (b) hold together**: over `ℤ`, `c C₀ = 1`, `P = 1 ∈ 𝒞` and `Z₀ = 1` -/
theorem theorem2b_consistent :
    ∃ (C0 c t r : Int) (P : Nat → Int), c * C0 = 1 ∧ InC P ∧ ¬ Dv (2 : Int) 1 (Zseq C0 t r P 0) :=
  ⟨1, 1, 0, 0, fun _ => 1, rfl, InC.const 1, by
    intro ⟨y, hy⟩; simp only [Zseq, Nat.zero_mod, ↓reduceIte, Int.pow_one] at hy; omega⟩

theorem zseq_one : Zseq (1 : Int) 0 0 (fun _ => 1) = fun _ => 1 := by
  funext j; simp only [Zseq]; split <;> simp [Int.one_pow]

/-- **(152)'s premises hold together**: over `ℤ`, with `Z = 1`, `∇Z = 0` and `∇³Z = 0` -/
theorem law152_consistent :
    ∃ (C0 c t r : Int) (P : Nat → Int), c * C0 = 1 ∧ InC P ∧ ¬ Dv (2 : Int) 1 (Zseq C0 t r P 0) ∧
      (∀ j, Dv (2 : Int) 2 (nabla (Zseq C0 t r P) j)) ∧ Dv (2 : Int) 4 (nab 3 (Zseq C0 t r P) 0) := by
  refine ⟨1, 1, 0, 0, fun _ => 1, rfl, InC.const 1, ?_, fun j => ?_, ?_⟩
  · intro ⟨y, hy⟩; simp only [Zseq, Nat.zero_mod, ↓reduceIte, Int.pow_one] at hy; omega
  · rw [zseq_one]
    have := nab_const 0 (1 : Int) j
    simp only [nab] at this
    rw [this]; exact Dv.zero _
  · rw [zseq_one, nab_const]; exact Dv.zero _

/-- **The measure of Theorem W** over `ℤ/9` at `p = 3`: `Y` constant -/
def katz9 : KatzMeasure (Fin 9) where
  p := 3
  Y := fun _ => 1
  diff := fun l t => by
    match l with
    | 0 => exact Dv.zero_exp _
    | l + 1 => rw [nab_const]; exact Dv.zero _

theorem three_not_unit : ¬ Dv (3 : Fin 9) 1 1 := by
  intro ⟨y, hy⟩
  revert y
  decide

/-- **(148)'s premises hold together**: over `ℤ/9`, 2 is a unit, `p = 3` is not, and the signs are 1 -/
theorem law148_consistent :
    ∃ (K : KatzMeasure (Fin 9)) (K1inv y0 h : Fin 9) (s : Nat → Fin 9), (∀ t, s t = 1 ∨ s t = -1) ∧
      (∃ k, k * K1inv = 1) ∧ y0 * K.Y 0 = 1 ∧ 2 * h = 1 ∧ ¬ Dv K.p 1 1 ∧
      ∀ t, Dv K.p 1 (s t * (K1inv * K.Y t) - s 0 * (K1inv * K.Y 0)) :=
  ⟨katz9, 1, 1, 5, fun _ => 1, fun _ => Or.inl rfl, ⟨1, by decide⟩, by decide, by decide, three_not_unit,
    fun _ => ⟨0, by show (1 : Fin 9) * (1 * 1) - 1 * (1 * 1) = 3 ^ 1 * 0; decide⟩⟩

/-- **(142)'s premise holds**: the measure at `p = 3` -/
theorem law142_consistent : ∃ K : KatzMeasure (Fin 9), K.p = 3 := ⟨katz9, rfl⟩

/-- **The step of (138) has its premises**: `Y₀ = s₀ K₁ F₀` and `Y₁ = s₁ K₁ T⁻¹ F₁` with units `K₁`, `T` and
`s₁² = 1`, all 1 -/
theorem law138_consistent :
    ∃ (K : KatzMeasure (Fin 9)) (F0 F1 K1 k1 T Tinv s0 s1 : Fin 9), K.Y 0 = s0 * K1 * F0 ∧
      K.Y 1 = s1 * K1 * Tinv * F1 ∧ k1 * K1 = 1 ∧ T * Tinv = 1 ∧ s1 * s1 = 1 :=
  ⟨katz9, 1, 1, 1, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide⟩

/-- the constant measure `Y = 3` over `ℤ/9` at `p = 3` -/
def katz9three : KatzMeasure (Fin 9) where
  p := 3
  Y := fun _ => 3
  diff := fun l t => by
    match l with
    | 0 => exact Dv.zero_exp _
    | l + 1 => rw [nab_const]; exact Dv.zero _

/-- **(139) at `a = 1` has its premises**: `α = 3`, `ᾱ = 4`, so `N_𝔮 = (1 - 3)(1 - 4) ≡ 0` and `a_𝔮 = 7` is a unit;
`E_0 = ᾱ - 1 = 3`, `X_0 = 1`, `E_{p-1} = 1` and `X_{p-1} = 3` -/
theorem law139_consistent :
    ∃ (K : KatzMeasure (Fin 9)) (a ab ai E0 X0 E1 X1 K1 k1 T Tinv s0 s1 e1 w : Fin 9), Dv K.p 1 a ∧
      Dv K.p 1 ((1 - a) * (1 - ab)) ∧ ai * (a + ab) = 1 ∧ K.Y 0 = s0 * K1 * (E0 * X0) ∧
      K.Y 1 = s1 * K1 * Tinv * (E1 * X1) ∧ k1 * K1 = 1 ∧ T * Tinv = 1 ∧ s1 * s1 = 1 ∧ E0 = (ab - 1) * w ∧
      e1 * E1 = 1 ∧ X1 ≠ 0 :=
  ⟨katz9three, 3, 4, 4, 3, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isPrime_five : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have key : ∀ d, d ≤ 5 → d ∣ 5 → d = 1 ∨ d = 5 := by decide
  exact key d (Nat.le_of_dvd (by decide) hd) hd

/-- **The inert setting at `p = 5`**: `p² - 1 = 24 = 8 ⋅ 3` -/
def setting5 : InertP.Setting where
  p := 5
  n := 8
  M := 3
  prime := isPrime_five
  five_le := by decide
  nM := by decide
  M_odd := by decide
  one_lt_M := by decide

/-! ## (156) -/

theorem z2_int : Law156.Z2 (fun _ : Int => True) where
  sub := fun _ _ _ _ => trivial
  half := fun _ _ _ _ => trivial
  res := by
    intro x _
    rcases Int.emod_two_eq x with h | h
    · exact Or.inl ⟨x / 2, by simp only [Int.pow_one]; omega⟩
    · exact Or.inr ⟨(x - 1) / 2, by simp only [Int.pow_one]; omega⟩

/-- `P_j = 1 + 2j` -/
def linP (j : Nat) : Int := 1 + 2 * (j : Int)

theorem nab_zero_fun : ∀ (i j : Nat), nab i (fun _ => (0 : Int)) j = 0
  | 0, _ => rfl
  | i + 1, j => nab_const i 0 j

theorem nab_linP (i j : Nat) : nab (i + 2) linP j = 0 := by
  rw [← Law156.nab_nab 2 i linP]
  have e : nab 2 linP = fun _ => (0 : Int) := by funext j; simp only [nab, nabla, linP]; omega
  rw [e, nab_zero_fun]

theorem inC_linP : InC linP := by
  intro i j
  match i with
  | 0 => exact Dv.zero_exp _
  | 1 => refine ⟨1, ?_⟩; simp [nab, nabla, linP]; omega
  | i + 2 => rw [nab_linP]; exact Dv.zero _

theorem zseq_lin (j : Nat) : Zseq (1 : Int) (-1) 0 linP j = if j % 2 = 0 then linP j else -linP j := by
  simp only [Zseq]; split <;> simp [Int.one_pow]

theorem dv_of_emod {m : Nat} {x : Int} (h : x % 2 ^ m = 0) : Dv (2 : Int) m x :=
  ⟨x / 2 ^ m, by have := Int.emod_add_mul_ediv x (2 ^ m); omega⟩

theorem not_dv_of_emod {m : Nat} {x : Int} (h : x % 2 ^ m ≠ 0) : ¬ Dv (2 : Int) m x := by
  intro ⟨y, hy⟩; exact h (by rw [hy]; exact Int.mul_emod_right _ _)

/-- **(156)'s premises where `∇² Z_0 ≡ 4 (mod 8)` hold together**: over `ℤ`, `P_j = 1 + 2j`, `κ = -1`, `ρ = 1` -/
theorem law156_odd_consistent :
    ∃ (S : Int → Prop) (C0 c t r : Int) (P : Nat → Int), Law156.Z2 S ∧ c * C0 = 1 ∧ InC P ∧ InD 6 (nab 4 P) ∧
      (∀ j, S (Zseq C0 t r P j)) ∧ ¬ Dv (2 : Int) 1 (Zseq C0 t r P 0) ∧
      (∀ j, Dv (2 : Int) 2 (nabla (Zseq C0 t r P) j)) ∧ Dv (2 : Int) 4 (nab 3 (Zseq C0 t r P) 0) ∧
      ¬ Dv (2 : Int) 3 (nab 2 (Zseq C0 t r P) 0) := by
  refine ⟨fun _ => True, 1, 1, -1, 0, linP, z2_int, rfl, inC_linP,
    InD.zero_seq 6 (fun j => nab_linP 2 j), fun _ => trivial, ?_, fun j => ?_, ?_, ?_⟩
  · rw [zseq_lin]; exact not_dv_of_emod (by simp [linP])
  · apply dv_of_emod; simp only [nabla, zseq_lin, linP]; split <;> split <;> omega
  · apply dv_of_emod; simp [nab, nabla, zseq_lin, linP]
  · apply not_dv_of_emod; simp [nab, nabla, zseq_lin, linP]

/-- **The period is 4, not 2**: in the model of `law156_odd_consistent`, `∇^ℓ Z_0 = -2^ℓ (ℓ + 1)` at odd `ℓ`, so
`v(∇³ Z_0) = 5` while `v(∇⁵ Z_0) = 6`: the bound of (152) is reached at `ℓ = 5` and not at `ℓ = 3` -/
theorem law156_period_four :
    Dv (2 : Int) 5 (nab 3 (Zseq (1 : Int) (-1) 0 linP) 0) ∧ ¬ Dv (2 : Int) 7 (nab 5 (Zseq (1 : Int) (-1) 0 linP) 0) := by
  refine ⟨dv_of_emod ?_, not_dv_of_emod ?_⟩ <;> simp [nab, nabla, zseq_lin, linP]

/-- **(156)'s premises where `8 ∣ ∇² Z_0` hold together**: over `ℤ`, `Z = 1`, with `m₀ = 1` -/
theorem law156_even_consistent :
    ∃ (S : Int → Prop) (C0 c t r : Int) (P : Nat → Int) (m0 : Nat), Law156.Z2 S ∧ c * C0 = 1 ∧ InC P ∧
      InD (m0 + 2) (nab m0 P) ∧ (∀ j, S (Zseq C0 t r P j)) ∧ ¬ Dv (2 : Int) 1 (Zseq C0 t r P 0) ∧
      (∀ j, Dv (2 : Int) 2 (nabla (Zseq C0 t r P) j)) ∧ Dv (2 : Int) 4 (nab 3 (Zseq C0 t r P) 0) ∧
      Dv (2 : Int) 3 (nab 2 (Zseq C0 t r P) 0) := by
  refine ⟨fun _ => True, 1, 1, 0, 0, fun _ => 1, 1, z2_int, rfl, InC.const 1,
    InD.zero_seq 3 (fun j => nab_const 0 1 j), fun _ => trivial, ?_, fun j => ?_, ?_, ?_⟩
  · intro ⟨y, hy⟩; simp only [Zseq, Nat.zero_mod, ↓reduceIte, Int.pow_one] at hy; omega
  · rw [zseq_one]; have := nab_const 0 (1 : Int) j; simp only [nab] at this; rw [this]; exact Dv.zero _
  · rw [zseq_one, nab_const]; exact Dv.zero _
  · rw [zseq_one, nab_const]; exact Dv.zero _

end ThetaLaws.Weights.Models
