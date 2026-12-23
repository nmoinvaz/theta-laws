import ThetaLaws.Ternary.Inert259B
import ThetaLaws.Ternary.Inert262Affine

/-!
# Law (262): `Inert259B` is the case `k = 2` of `Inert262Affine`

`Inert259B.lean` states Steps 1 to 3 of Theorem B of `inert-259.md` for the sixteen classes `c = x₁ + 2x₂ + 4x₃ + 8x₄`
with `Nat` values taken mod 2. A `Cross16` and an `Isog16` become a `Cross` and an `IsogK` of
`Inert262Affine.lean` at `k = 2` (`cross_of_16`, `isog_of_16`), with `κ' x = [κ (code x) odd]`. From the general
`affine` and `three_base` this file recovers `Inert259B.affine16` (`affine16_of_general`) and
`Inert259B.three_base16` (`three_base16_of_general`) with the same statements. `mutant_a₃` shows that
`three_base16` fails when `a₃` differs between the two matrices.
-/

namespace ThetaLaws.Ternary.Inert262Inst259

open ThetaLaws.Ternary.F2Sum ThetaLaws.Ternary.Inert262Affine

def nb (n : Nat) : Bool := n % 2 == 1

def bn (e : Bool) : Nat := if e then 1 else 0

theorem nb_add (m n : Nat) : nb (m + n) = (nb m ^^ nb n) := by
  unfold nb
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

theorem nb_mul (m n : Nat) : nb (m * n) = (nb m && nb n) := by
  unfold nb
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2]

theorem nb_bn (e : Bool) : nb (bn e) = e := by cases e <;> rfl

theorem nb_eq {m n : Nat} : m % 2 = n % 2 ↔ nb m = nb n := by
  unfold nb
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;>
    simp [h1, h2]

theorem bn_le (e : Bool) : bn e ≤ 1 := by cases e <;> decide

/-- the class at 2, `u = x₁ + 2x₂` -/
def code2 (u : Bool × Bool) : Nat := bn u.1 + 2 * bn u.2

/-- the class `c = x₁ + 2x₂ + 4x₃ + 8x₄` -/
def code4 (x : Vec (2 + 2)) : Nat :=
  bn (x 0) + 2 * bn (x (Fin.succ 0)) + 4 * bn (clsq x 0) + 8 * bn (clsq x (Fin.succ 0))

/-- the bits of `c` -/
def bits (c : Nat) : Vec (2 + 2) := fun i => decide (c / 2 ^ i.val % 2 = 1)

theorem code4_bits : ∀ c, c < 16 → code4 (bits c) = c := by decide

theorem code4_zero : code4 (zero (2 + 2)) = 0 := by decide

theorem code4_ev0 : code4 (ev (0 : Fin (2 + 2))) = 1 := by decide

theorem code4_ev1 : code4 (ev (Fin.succ (0 : Fin (2 + 1)))) = 2 := by decide

def kap (κ : Nat → Nat) : Vec (2 + 2) → Bool := fun x => nb (κ (code4 x))

def phi2 (Φ₂ : Nat → Nat → Nat) : Bool × Bool → Bool × Bool → Bool := fun u v => nb (Φ₂ (code2 u) (code2 v))

def phiq (Φ₃ Φ₄ : Nat → Nat → Nat) : Fin 2 → Bool → Bool → Bool := fun t e e' =>
  if t.val = 0 then nb (Φ₃ (bn e) (bn e')) else nb (Φ₄ (bn e) (bn e'))

theorem code4_split (x : Vec (2 + 2)) :
    code4 x < 16 ∧ code4 x % 4 = code2 (cls2 x) ∧ code4 x / 4 % 2 = bn (clsq x 0) ∧
      code4 x / 8 = bn (clsq x (Fin.succ 0)) := by
  have h0 := bn_le (x 0)
  have h1 := bn_le (x (Fin.succ 0))
  have h2 := bn_le (clsq x 0)
  have h3 := bn_le (clsq x (Fin.succ 0))
  simp only [code4, code2, cls2]
  omega

theorem cross_of_16 {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} (hκ : Inert259B.Cross16 κ Φ₂ Φ₃ Φ₄) :
    Cross (kap κ) (phi2 Φ₂) (phiq Φ₃ Φ₄) := by
  intro x y
  obtain ⟨l1, a1, b1, c1⟩ := code4_split x
  obtain ⟨l2, a2, b2, c2⟩ := code4_split y
  have h := hκ (code4 x) (code4 y) l1 l2
  rw [a1, a2, b1, b2, c1, c2] at h
  have h' := nb_eq.mp h
  rw [nb_add, nb_add, nb_add] at h'
  simp only [kap, phi2, phiq, xsum_succ, xsum_zero]
  simp only [clsq] at h' ⊢
  simpa using h'

theorem isog_of_16 {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat} (hI : Inert259B.Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) :
    IsogK (phi2 Φ₂) (phiq Φ₃ Φ₄) (nb a₂) (fun t => if t.val = 0 then nb a₃ else nb a₄) := by
  have c2 : ∀ u : Bool × Bool, code2 u < 4 := by
    intro u
    cases u with | mk a b => cases a <;> cases b <;> decide
  refine ⟨fun u => ?_, fun t e => ?_, fun p q => ?_, fun t e => ?_⟩
  · have := hI.same₂ (code2 u) (c2 u)
    simpa [phi2, nb] using this
  · have h3 := hI.same₃ (bn e) (by cases e <;> decide)
    have h4 := hI.same₄ (bn e) (by cases e <;> decide)
    by_cases h : t.val = 0
    · simpa [phiq, nb, h] using h3
    · simpa [phiq, nb, h] using h4
  · have := hI.isog₂ (code2 (p, q)) (c2 _)
    have e : (code2 (p, q) + 2) % 4 = code2 (p, !q) := by cases p <;> cases q <;> decide
    rw [e] at this
    exact (nb_eq.mp this)
  · by_cases h : t.val = 0
    · have := hI.isog₃ (bn e) (by cases e <;> decide)
      have e' : (bn e + 1) % 2 = bn (!e) := by cases e <;> decide
      rw [e'] at this
      simpa [phiq, h] using nb_eq.mp this
    · have := hI.isog₄ (bn e) (by cases e <;> decide)
      have e' : (bn e + 1) % 2 = bn (!e) := by cases e <;> decide
      rw [e'] at this
      simpa [phiq, h] using nb_eq.mp this

/-- `Inert259B.affine16`, from `Inert262Affine.affine` at `k = 2` -/
theorem affine16_of_general {κ : Nat → Nat} {Φ₂ Φ₃ Φ₄ : Nat → Nat → Nat} {a₂ a₃ a₄ : Nat}
    (hκ : Inert259B.Cross16 κ Φ₂ Φ₃ Φ₄) (hI : Inert259B.Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄) :
    ∀ c, c < 16 → κ c % 2 =
      (κ 0 + (κ 1 + κ 0) * (c % 2) + a₂ * (c / 2 % 2) + a₃ * (c / 4 % 2) + a₄ * (c / 8)) % 2 := by
  intro c hc
  have h := affine (cross_of_16 hκ) (isog_of_16 hI) (bits c)
  obtain ⟨-, a1, b1, c1⟩ := code4_split (bits c)
  rw [code4_bits c hc] at a1 b1 c1
  simp only [clsq, code2, cls2] at a1 b1 c1
  simp only [kap, code4_bits c hc, code4_zero, code4_ev0] at h
  have key : nb (κ c) = nb ((κ 0 + (κ 1 + κ 0) * (c % 2) + a₂ * (c / 2 % 2) + a₃ * (c / 4 % 2) + a₄ * (c / 8))) := by
    rw [h]
    have e1 : c % 2 = bn (bits c 0) := by
      have := bn_le (bits c 0); have := bn_le (bits c (Fin.succ 0)); omega
    have e2 : c / 2 % 2 = bn (bits c (Fin.succ 0)) := by
      have := bn_le (bits c 0); have := bn_le (bits c (Fin.succ 0)); omega
    rw [e1, e2, b1, c1]
    simp only [nb_add, nb_mul, nb_bn, aff, xsum_succ, xsum_zero]
    simp
  exact nb_eq.mpr key

/-- `Inert259B.three_base16`, from `Inert262Affine.three_base` at `k = 2` -/
theorem three_base16_of_general {κ κ' : Nat → Nat} {Φ₂ Φ₃ Φ₄ Φ₂' Φ₃' Φ₄' : Nat → Nat → Nat} {a₂ a₂' a₃ a₄ : Nat}
    (hκ : Inert259B.Cross16 κ Φ₂ Φ₃ Φ₄) (hI : Inert259B.Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄)
    (hκ' : Inert259B.Cross16 κ' Φ₂' Φ₃' Φ₄') (hI' : Inert259B.Isog16 Φ₂' Φ₃' Φ₄' a₂' a₃ a₄)
    (h0 : κ 0 % 2 = κ' 0 % 2) (h1 : κ 1 % 2 = κ' 1 % 2) (h2 : κ 2 % 2 = κ' 2 % 2) :
    ∀ c, c < 16 → κ c % 2 = κ' c % 2 := by
  intro c hc
  have h := three_base (cross_of_16 hκ) (isog_of_16 hI) (cross_of_16 hκ') (isog_of_16 hI')
    (by simpa only [kap, code4_zero] using nb_eq.mp h0) (by simpa only [kap, code4_ev0] using nb_eq.mp h1)
    (by simpa only [kap, code4_ev1] using nb_eq.mp h2) (bits c)
  simp only [kap, code4_bits c hc] at h
  exact nb_eq.mpr h

/-- mutant: `Inert259B.three_base16` with `a₃` allowed to differ between the two matrices fails: `κ = 0` and
`κ' = x₃` agree at `0, e₁, e₂` and differ at `c = 4` -/
theorem mutant_a₃ :
    ∃ (κ κ' : Nat → Nat) (Φ₂ Φ₃ Φ₄ Φ₂' Φ₃' Φ₄' : Nat → Nat → Nat) (a₂ a₂' a₃ a₃' a₄ : Nat),
      Inert259B.Cross16 κ Φ₂ Φ₃ Φ₄ ∧ Inert259B.Isog16 Φ₂ Φ₃ Φ₄ a₂ a₃ a₄ ∧
      Inert259B.Cross16 κ' Φ₂' Φ₃' Φ₄' ∧ Inert259B.Isog16 Φ₂' Φ₃' Φ₄' a₂' a₃' a₄ ∧
      κ 0 % 2 = κ' 0 % 2 ∧ κ 1 % 2 = κ' 1 % 2 ∧ κ 2 % 2 = κ' 2 % 2 ∧ ¬ κ 4 % 2 = κ' 4 % 2 := by
  refine ⟨fun _ => 0, fun c => c / 4 % 2, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun e e' => e + e', fun _ _ => 0, 0, 0, 0, 1, 0, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · intro c₀ c h₀ h; simp
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro c₀ c h₀ h; simp only [Nat.add_zero]; omega
  · refine ⟨fun _ _ => rfl, fun e he => by omega, fun _ _ => rfl, fun _ _ => rfl,
      fun e he => by omega, fun _ _ => rfl⟩

end ThetaLaws.Ternary.Inert262Inst259

#print axioms ThetaLaws.Ternary.Inert262Inst259.affine16_of_general
#print axioms ThetaLaws.Ternary.Inert262Inst259.three_base16_of_general
#print axioms ThetaLaws.Ternary.Inert262Inst259.mutant_a₃
