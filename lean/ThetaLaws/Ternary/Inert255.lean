import ThetaLaws.Ternary.Inert255Def
import ThetaLaws.Ternary.Inert255Grp0
import ThetaLaws.Ternary.Inert255Grp1
import ThetaLaws.Ternary.Inert255Cup0
import ThetaLaws.Ternary.Inert255Cup1
import ThetaLaws.Ternary.Inert255Cup2
import ThetaLaws.Ternary.Inert255Cup3
import ThetaLaws.Ternary.Inert255Cup4
import ThetaLaws.Ternary.Inert255Cup5

/-!
# Law (255) at `d = 43` and 163: `proofs/inert-255.md`, Steps 5 and 7

`E[2] = V`, the vectors of `𝔽₂³` with coordinate sum 0, one coordinate for each root of the cubic, the Weil
pairing the dot product. Two Selmer classes `ξ₁, ξ₂` and the action on `E[2]` map `G_ℚ` onto
`Γ₀ = (V ⊕ V) ⋊ S₃`, of order 96. Step 5 transfers the cup product `y₁ ∪ y₂` of the two Kummer characters of
`L = ℚ(E[2])` to `ℚ` and finds the cup product `ξ₁ ∪ ξ₂` of the Weil pairing: `cup_eq_cor`, on `Γ₀`.

Step 7 adds the twisting formula of Steps 3–6 to four base cases. The formula, the classes of the family at 2 and
the values of `ellrank` and of the count at the base cases are hypotheses: `Twist255`, `Classes255`,
`Base43` and `Base163`. `law255_43` and `law255_163` conclude that the pairing is nondegenerate exactly where
the count is even, and `twist_square` that two members of a class at 2 have product a square in `ℚ₂`.
-/

namespace ThetaLaws.Ternary.Inert255

theorem group_ok :
    (∀ g, g < 96 → mul 0 g = g ∧ mul g 0 = g ∧ mul g (ginv g) = 0 ∧ ginv g < 96) ∧
    ∀ g, g < 96 → ∀ h, h < 96 → mul g h < 96 := by
  constructor
  · intro g hg
    by_cases h0 : g < 48
    · have := group_blk_0 (g - 0) (by omega)
      rwa [show 0 + (g - 0) = g by omega] at this
    · have := group_blk_1 (g - 48) (by omega)
      rwa [show 48 + (g - 48) = g by omega] at this
  · intro g hg h hh
    by_cases h0 : g < 48
    · have := mul_blk_0 (g - 0) (by omega) h hh
      rwa [show 0 + (g - 0) = g by omega] at this
    · have := mul_blk_1 (g - 48) (by omega) h hh
      rwa [show 48 + (g - 48) = g by omega] at this

theorem hcos_stab : ∀ g, g < 96 → ∀ i, i < 3 → pm (gs (hcos g i)) 0 = 0 := by
  intro g hg i hi
  by_cases h0 : g < 48
  · have := hcos_blk_0 (g - 0) (by omega) i hi
    rwa [show 0 + (g - 0) = g by omega] at this
  · have := hcos_blk_1 (g - 48) (by omega) i hi
    rwa [show 48 + (g - 48) = g by omega] at this

/-- Step 5: `ξ₁ ∪ ξ₂ = Cor(y₁ ∪ y₂)` on `Γ₀`, at every pair -/
theorem cup_eq_cor : ∀ g, g < 96 → ∀ h, h < 96 → cup g h = cor g h := by
  intro g hg h hh
  by_cases h0 : g < 16
  · have := cup_cor_0 (g - 0) (by omega) h hh
    rwa [show 0 + (g - 0) = g by omega] at this
  by_cases h1 : g < 32
  · have := cup_cor_1 (g - 16) (by omega) h hh
    rwa [show 16 + (g - 16) = g by omega] at this
  by_cases h2 : g < 48
  · have := cup_cor_2 (g - 32) (by omega) h hh
    rwa [show 32 + (g - 32) = g by omega] at this
  by_cases h3 : g < 64
  · have := cup_cor_3 (g - 48) (by omega) h hh
    rwa [show 48 + (g - 48) = g by omega] at this
  by_cases h4 : g < 80
  · have := cup_cor_4 (g - 64) (by omega) h hh
    rwa [show 64 + (g - 64) = g by omega] at this
  have := cup_cor_5 (g - 80) (by omega) h hh
  rwa [show 80 + (g - 80) = g by omega] at this

/-- both sides take the value 1: at `ξ₁(g) = 101`, `ξ₂(h) = 110` and `σ = 1` -/
theorem cup_control : cup 48 18 = 1 ∧ cor 48 18 = 1 := by decide

/-! ## Step 7 -/

/-- the class at 2 of a member of the family: 0 for `m ≡ 3`, 1 for `m ≡ 7 (mod 8)`, 2 and 3 for `m = 4n` with
`n ≡ 1` and `5 (mod 8)` -/
def cls2 (m : Nat) : Nat := if m % 8 = 3 then 0 else if m % 8 = 7 then 1 else if m / 4 % 8 = 1 then 2 else 3

/-- `-m` fundamental with `8 ∤ m` -/
def InFamily (m : Nat) : Prop := m % 8 = 3 ∨ m % 8 = 7 ∨ (m % 4 = 0 ∧ (m / 4 % 8 = 1 ∨ m / 4 % 8 = 5))

theorem cls2_lt (m : Nat) : cls2 m < 4 := by
  unfold cls2
  repeat' split
  all_goals omega

theorem odd_sq {a b : Nat} (hab : a % 8 = b % 8) (ha : a % 2 = 1) : a * b % 8 = 1 := by
  rw [Nat.mul_mod, ← hab]
  rcases (by omega : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7) with e | e | e | e <;> rw [e]

theorem cls2_eq {m : Nat} (h : InFamily m) :
    (m % 8 = 3 ∧ cls2 m = 0) ∨ (m % 8 = 7 ∧ cls2 m = 1) ∨ (m % 4 = 0 ∧ m / 4 % 8 = 1 ∧ cls2 m = 2) ∨
      (m % 4 = 0 ∧ m / 4 % 8 = 5 ∧ cls2 m = 3) := by
  unfold InFamily at h
  unfold cls2
  rcases h with e | e | ⟨e1, e | e⟩
  · exact Or.inl ⟨e, by simp [e]⟩
  · exact Or.inr (Or.inl ⟨e, by simp [e]⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨e1, e, ?_⟩))
    simp [show m % 8 ≠ 3 by omega, show m % 8 ≠ 7 by omega, e]
  · refine Or.inr (Or.inr (Or.inr ⟨e1, e, ?_⟩))
    simp [show m % 8 ≠ 3 by omega, show m % 8 ≠ 7 by omega, e]

/-- two members of the family in one class at 2 have `mm₀` a square in `ℚ₂`, so `D' = D/D₀` is one -/
theorem twist_square {m m₀ : Nat} (h : InFamily m) (h₀ : InFamily m₀) (hc : cls2 m = cls2 m₀) :
    (m % 2 = 1 ∧ m * m₀ % 8 = 1) ∨ (m % 4 = 0 ∧ m₀ % 4 = 0 ∧ (m / 4) * (m₀ / 4) % 8 = 1) := by
  rcases cls2_eq h with ⟨e, c⟩ | ⟨e, c⟩ | ⟨e1, e, c⟩ | ⟨e1, e, c⟩ <;>
    rcases cls2_eq h₀ with ⟨f, d⟩ | ⟨f, d⟩ | ⟨f1, f, d⟩ | ⟨f1, f, d⟩ <;> rw [c, d] at hc <;>
    first
    | (exact absurd hc (by decide))
    | (exact Or.inl ⟨by omega, odd_sq (by omega) (by omega)⟩)
    | (exact Or.inr ⟨e1, f1, odd_sq (by omega) (by omega)⟩)

/-- Steps 3–6: `t(-m) + t(-m₀) ≡ n(m) + n(m₀) (mod 2)` for members of the family in one class at 2, with `t`
the bit of the Cassels–Tate pairing on `Sel₂ = ⟨ξ₁, ξ₂⟩` and `n` the count of the primes of `m` in `𝒮_d` -/
def Twist255 (Fam : Nat → Prop) (t n : Nat → Nat) : Prop :=
  ∀ m m₀, Fam m → Fam m₀ → cls2 m = cls2 m₀ → (t m + t m₀) % 2 = (n m + n m₀) % 2

/-- the base cases at 43, `m = 11, 23, 4, 52`: `t = [s = 2]` from `ellrank`, `n` from `factormod` of `P_43` -/
def Base43 (Fam : Nat → Prop) (t n : Nat → Nat) : Prop :=
  Fam 11 ∧ Fam 23 ∧ Fam 4 ∧ Fam 52 ∧
    t 11 = 0 ∧ t 23 = 1 ∧ t 4 = 1 ∧ t 52 = 0 ∧ n 11 = 1 ∧ n 23 = 0 ∧ n 4 = 0 ∧ n 52 = 1

/-- the base cases at 163, `m = 43, 47, 4, 212` -/
def Base163 (Fam : Nat → Prop) (t n : Nat → Nat) : Prop :=
  Fam 43 ∧ Fam 47 ∧ Fam 4 ∧ Fam 212 ∧
    t 43 = 0 ∧ t 47 = 0 ∧ t 4 = 1 ∧ t 212 = 1 ∧ n 43 = 1 ∧ n 47 = 1 ∧ n 4 = 0 ∧ n 212 = 0

theorem step7 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist255 Fam t n) (b : Nat → Nat)
    (hb : ∀ c, c < 4 → Fam (b c) ∧ cls2 (b c) = c ∧ (t (b c) + n (b c)) % 2 = 1) {m : Nat} (hm : Fam m) :
    (t m + n m) % 2 = 1 := by
  have h4 := cls2_lt m
  obtain ⟨f, c, v⟩ := hb (cls2 m) h4
  have := hT m (b (cls2 m)) hm f c.symm
  omega

def base43 (c : Nat) : Nat := if c = 0 then 11 else if c = 1 then 23 else if c = 2 then 4 else 52
def base163 (c : Nat) : Nat := if c = 0 then 43 else if c = 1 then 47 else if c = 2 then 4 else 212

/-- (255) in its Cassels–Tate form at 43: the pairing is nondegenerate, `t = 1`, exactly where `n` is even -/
theorem law255_43 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist255 Fam t n) (hB : Base43 Fam t n)
    {m : Nat} (hm : Fam m) : (t m + n m) % 2 = 1 := by
  obtain ⟨f11, f23, f4, f52, t11, t23, t4, t52, n11, n23, n4, n52⟩ := hB
  refine step7 hT base43 (fun c hc => ?_) hm
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · exact ⟨f11, by decide, by simp [base43, t11, n11]⟩
  · exact ⟨f23, by decide, by simp [base43, t23, n23]⟩
  · exact ⟨f4, by decide, by simp [base43, t4, n4]⟩
  · exact ⟨f52, by decide, by simp [base43, t52, n52]⟩

/-- (255) in its Cassels–Tate form at 163 -/
theorem law255_163 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist255 Fam t n) (hB : Base163 Fam t n)
    {m : Nat} (hm : Fam m) : (t m + n m) % 2 = 1 := by
  obtain ⟨f43, f47, f4, f212, t43, t47, t4, t212, n43, n47, n4, n212⟩ := hB
  refine step7 hT base163 (fun c hc => ?_) hm
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · exact ⟨f43, by decide, by simp [base163, t43, n43]⟩
  · exact ⟨f47, by decide, by simp [base163, t47, n47]⟩
  · exact ⟨f4, by decide, by simp [base163, t4, n4]⟩
  · exact ⟨f212, by decide, by simp [base163, t212, n212]⟩

theorem base_family : InFamily 11 ∧ InFamily 23 ∧ InFamily 4 ∧ InFamily 52 ∧ InFamily 43 ∧ InFamily 47 ∧
    InFamily 212 := by
  unfold InFamily; decide

/-- the hypotheses at each `d` hold together, on the base cases, with `t ≡ 1 + n` -/
theorem law255_consistent :
    (∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist255 Fam t n ∧ Base43 Fam t n) ∧
      ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist255 Fam t n ∧ Base163 Fam t n := by
  refine ⟨⟨InFamily, fun m => (1 + (if m = 11 ∨ m = 52 then 1 else 0)) % 2,
    fun m => if m = 11 ∨ m = 52 then 1 else 0, fun m m₀ _ _ _ => ?_, ?_⟩,
    ⟨InFamily, fun m => (1 + (if m = 43 ∨ m = 47 then 1 else 0)) % 2,
    fun m => if m = 43 ∨ m = 47 then 1 else 0, fun m m₀ _ _ _ => ?_, ?_⟩⟩
  · simp only; split <;> split <;> omega
  · have := base_family; unfold Base43; refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, ?_⟩; decide
  · simp only; split <;> split <;> omega
  · have := base_family
    unfold Base163
    refine ⟨this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.1, this.2.2.2.2.2.2, ?_⟩
    decide

end ThetaLaws.Ternary.Inert255
