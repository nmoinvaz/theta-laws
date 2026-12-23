import ThetaLaws.Ternary.Forms45
import ThetaLaws.Ternary.Biquadratic

/-!
# Law (45): `twists-45.md`, Steps 3–7

`Λ(d) = √(7d) L(E^{(d)}, 1)/(2πΩ)` for 49a1. Waldspurger's theorem makes `Λ(d)/Θ(d)²` constant on each class of
`d` in `ℚ₂^×/□ × ℚ₇^×/□`, and one `d` per class fixes the constant. Here the 16 classes come from `d mod 8` and
`(d/7)`, `Θ(d)` is recomputed at the 16 representatives by counting, and the constants are exact rational
equalities. The L-values enter only through `r = L(E^{(D)}, 1)√D/Ω⁺` at the representatives, entered as data
under `ModSym45`. Waldspurger's corollary is the hypothesis `Waldspurger45`.
-/

namespace ThetaLaws.Ternary

/-! ## Squarefree numbers -/

/-- `d` is squarefree -/
def Sqfree (d : Nat) : Prop := ∀ k : Nat, k * k ∣ d → k = 1

/-- the finite test of squarefreeness -/
def sqfreeB (d : Nat) : Bool := (List.range (d + 1)).all fun k => k < 2 || d % (k * k) != 0

theorem sqfree_of_B {d : Nat} (hd : 0 < d) (h : sqfreeB d = true) : Sqfree d := by
  intro k hk
  have hk0 : k ≠ 0 := by rintro rfl; rw [Nat.zero_mul, Nat.zero_dvd] at hk; omega
  have hkd : k ≤ d := Nat.le_trans (Nat.le_mul_self k) (Nat.le_of_dvd hd hk)
  have := List.all_eq_true.1 h k (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hk) h1

theorem IsPrime.sqfree {p : Nat} (hp : IsPrime p) : Sqfree p := by
  intro k hk
  rcases hp.2 k (Nat.dvd_trans (Nat.dvd_mul_right k k) hk) with h | h
  · exact h
  · rw [h] at hk
    have hp2 := hp.1
    have h1 := Nat.le_of_dvd (by omega) hk
    have h2 := Nat.mul_le_mul_right p hp2
    omega

theorem IsPrime.sqfree_two {p : Nat} (hp : IsPrime p) (h2 : p ≠ 2) : Sqfree (2 * p) := by
  intro k hk
  have hp2 := hp.1
  by_cases hpk : p ∣ k
  · obtain ⟨j, rfl⟩ := hpk
    have : p * p ∣ 2 * p := Nat.dvd_trans ⟨j * j, by rw [Nat.mul_mul_mul_comm]⟩ hk
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_right (by omega) this)
    omega
  · have hc : Nat.Coprime k p := by
      rcases hp.2 _ (Nat.gcd_dvd_right k p) with e | e
      · exact e
      · exact absurd (e ▸ Nat.gcd_dvd_left k p) hpk
    have h2' : k * k ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.mul_left hc hc) hk
    have := Nat.le_of_dvd (by decide) h2'
    have hk0 : k ≠ 0 := by rintro rfl; simp at h2'
    rcases (by omega : k = 1 ∨ 2 ≤ k) with e | e
    · exact e
    · have := Nat.mul_le_mul e e; omega

/-! ## Step 3: the classes -/

/-- the odd part of a squarefree `d` -/
def oddPart (d : Nat) : Nat := if d % 2 = 0 then d / 2 else d

/-- the class of squarefree `d > 0` prime to 7 in `ℚ₂^×/□ × ℚ₇^×/□`: whether `d` is even, its odd part mod 8,
and `(d/7)` (Serre, *A Course in Arithmetic*, Ch. II, §3.3, Theorems 3 and 4) -/
def cls (d : Nat) : Bool × Nat × Int := (d % 2 == 0, oddPart d % 8, leg7 d)

/-- the 16 classes -/
def allClasses : List (Bool × Nat × Int) :=
  [false, true].flatMap fun e => [1, 3, 5, 7].flatMap fun o => [1, -1].map fun l => (e, o, l)

theorem cls_mem {d : Nat} (hs : Sqfree d) (h7 : d % 7 ≠ 0) : cls d ∈ allClasses := by
  have h4 : d % 4 ≠ 0 := fun h => by have := hs 2 (Nat.dvd_of_mod_eq_zero h); omega
  have ho : oddPart d % 8 = 1 ∨ oddPart d % 8 = 3 ∨ oddPart d % 8 = 5 ∨ oddPart d % 8 = 7 := by
    unfold oddPart; split <;> omega
  have hl : leg7 d = 1 ∨ leg7 d = -1 := by
    unfold leg7
    by_cases h1 : d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 4
    · simp only [h1, ↓reduceIte, true_or]
    · simp only [h1, h7, ↓reduceIte, or_true]
  have he : (d % 2 == 0) = false ∨ (d % 2 == 0) = true := by cases (d % 2 == 0) <;> simp
  show (d % 2 == 0, oddPart d % 8, leg7 d) ∈ allClasses
  rcases he with e | e <;> rcases ho with o | o | o | o <;> rcases hl with l | l <;> rw [e, o, l] <;> decide

/-- the classes of `p` and `2p` for `p ≡ 3 (mod 4)`: odd part `p mod 8 ∈ {3, 7}`, and `(2p/7) = (p/7)` as
`(2/7) = 1` -/
theorem leg7_two (n : Nat) : leg7 (2 * n) = leg7 n := by
  unfold leg7
  have : (2 * n) % 7 = (2 * (n % 7)) % 7 := by omega
  rcases (by omega : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6) with
    h | h | h | h | h | h | h <;> rw [this, h] <;> simp

/-! ## Step 4: one `d` per class -/

/-- `√(d/D)`: `D = d` at `d ≡ 1 (mod 4)` and `D = 4d` otherwise -/
def sqrtRatio (d : Nat) : Rat := if d % 4 = 1 then 1 else 1 / 2

/-- `r₀ = L(E, 1)/Ω⁺`, by modular symbols (`check45.py`, part 4) -/
def r0 : Rat := 1 / 2

/-- the doc's table: `d`, `Θ(d)`, `r`, `Λ(d)`, `κ` -/
def table45 : List (Nat × Int × Rat × Rat × Rat) :=
  [(51, -2, 8, 4, 1), (15, 2, 8, 4, 1), (22, -2, 8, 4, 1), (30, 2, 8, 4, 1),
   (3, 1, 4, 2, 2), (31, -2, 16, 8, 2), (6, -1, 4, 2, 2), (94, 2, 16, 8, 2),
   (17, 1, 1, 1, 1), (1, 1, 1/2, 1/2, 1/2), (5, -2, 1, 1, 1/4), (29, 4, 2, 2, 1/8),
   (34, 1, 4, 2, 2), (2, -1, 2, 1, 1), (26, 2, 16, 8, 2), (58, -2, 8, 4, 1)]

/-- the constant of each class: `½(3 - (d/7))` times 1 at `d ≡ 3 (mod 4)` or even `d`, `½` at `d ≡ 1 (mod 8)` and
`⅛` at `d ≡ 5 (mod 8)` -/
def kappaC (c : Bool × Nat × Int) : Rat :=
  (if c.1 || c.2.1 % 4 = 3 then 1 else if c.2.1 % 8 = 1 then 1 / 2 else 1 / 8) * ((3 - c.2.2 : Int) : Rat) / 2

/-- **Step 4, the table.** At each of the 16 representatives: `d` is squarefree and prime to 7, `Θ(d)` counted
here is the table's and is nonzero, `Λ = r √(d/D)/(2r₀)` is the table's, `κ = Λ/Θ²` is the table's, and it is
`kappaC` of the class. The representatives have 16 distinct classes.
Weaker: the 16 values of `r` are data, not computed; `Θ` is recomputed. -/
theorem table45_ok :
    table45.all (fun (d, th, r, lam, k) => sqfreeB d && d % 7 != 0 && decide (0 < d) && Θbox d == th &&
      th != 0 && r * sqrtRatio d / (2 * r0) == lam && lam == k * (th : Rat) ^ 2 && k == kappaC (cls d)) ∧
    (table45.map fun row => cls row.1).Perm allClasses := by
  decide +kernel

/-- the first-line rows: `κ = ½(3 - (d/7))` on the classes of `p` and `2p`, `p ≡ 3 (mod 4)` -/
theorem table45_first_line :
    (table45.take 8).all (fun (d, _, _, _, k) => k == ((3 - leg7 d : Int) : Rat) / 2 &&
      (oddPart d % 4 == 3)) := by
  decide +kernel

/-! ## The cited theorems -/

/-- **Waldspurger's theorem in Purkait's form**, applied to `Θ_s` and `Θ_i`. Purkait, *Explicit application of
Waldspurger's theorem*, LMS J. Comput. Math. 16 (2013), Corollary 5.2
([arXiv:1208.4329](https://arxiv.org/abs/1208.4329)), from Waldspurger, J. Math. Pures Appl. 60 (1981), p. 483:
for squarefree `n₁, n₂ > 0` prime to 7 in one class of `ℚ₂^×/□ × ℚ₇^×/□`,
`Θ(n₁)² Λ(n₂) = Θ(n₂)² Λ(n₁)`.

It stands for more than the corollary: the membership `Θ_s, Θ_i ∈ S_{3/2}(196, (28/·), φ)` of `twists-45.md`,
Steps 1–2 (Hanke's Theorem 2.2.3, Sturm's bound, PARI's Hecke matrices and Purkait's Theorem 2); `χ(n₂/n₁) = 1`
and the Euler factor at 2 in one class; and Serre's description of the classes by `cls`. -/
def Waldspurger45 (Λ : Nat → Rat) : Prop :=
  ∀ n₁ n₂ : Nat, Sqfree n₁ → Sqfree n₂ → 0 < n₁ → 0 < n₂ → n₁ % 7 ≠ 0 → n₂ % 7 ≠ 0 → cls n₁ = cls n₂ →
    (Θ n₁ : Rat) ^ 2 * Λ n₂ = (Θ n₂ : Rat) ^ 2 * Λ n₁

/-- **Birch's formula with PARI's modular symbols** (`check45.py`, parts 4–5): at the 16 representatives,
`Λ(d) = r √(d/D)/(2r₀)` with `r = L(E^{(D)}, 1)√D/Ω⁺` computed exactly by modular symbols. It also stands for the
period `Ω⁺ = 2πΩ/√7`, from Rodriguez Villegas and Zagier, *Square roots of central values of Hecke L-series*
(1993), (1)–(2), with `r₀ = 1/2`. `Λ` takes rational values: `r` is a sum of modular symbols. -/
def ModSym45 (Λ : Nat → Rat) : Prop :=
  ∀ row ∈ table45, Λ row.1 = row.2.2.1 * sqrtRatio row.1 / (2 * r0)

/-! ## The constant on every class -/

theorem table45_row {row : Nat × Int × Rat × Rat × Rat} (h : row ∈ table45) :
    Sqfree row.1 ∧ row.1 % 7 ≠ 0 ∧ 0 < row.1 ∧ Θ row.1 = row.2.1 ∧ row.2.1 ≠ 0 ∧
      row.2.2.1 * sqrtRatio row.1 / (2 * r0) = kappaC (cls row.1) * (row.2.1 : Rat) ^ 2 := by
  have := List.all_eq_true.1 table45_ok.1 row h
  obtain ⟨d, th, r, lam, k⟩ := row
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := this
  have hd94 : d ≤ 94 := by
    have := List.mem_map_of_mem (f := fun row : Nat × Int × Rat × Rat × Rat => row.1) h
    simp only [table45] at this; simp at this; omega
  refine ⟨sqfree_of_B h3 h1, by simpa using h2, h3, by rw [Θ_box hd94]; exact h4, h5, ?_⟩
  rw [h6, h7, h8]

/-- **Steps 3–4: `Λ(d) = κ Θ(d)²` on every class.** For every squarefree `d > 0` prime to 7,
`Λ(d) = kappaC(cls d) Θ(d)²`, given Waldspurger's corollary and the modular-symbol values at the
representatives.
Weaker: `Λ` is any function that satisfies `Waldspurger45` and `ModSym45`; its link to `L`-values lives in those
hypotheses. -/
theorem kappa_all {Λ : Nat → Rat} (hW : Waldspurger45 Λ) (hM : ModSym45 Λ) {d : Nat} (hs : Sqfree d) (hd : 0 < d)
    (h7 : d % 7 ≠ 0) : Λ d = kappaC (cls d) * (Θ d : Rat) ^ 2 := by
  have hc := cls_mem hs h7
  rw [← table45_ok.2.mem_iff] at hc
  obtain ⟨row, hrow, hcl⟩ := List.mem_map.1 hc
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := table45_row hrow
  have w := hW d row.1 hs s1 hd s3 h7 s2 hcl.symm
  rw [hM row hrow, s6, s4, hcl] at w
  have hne : ((row.2.1 : Int) : Rat) ≠ 0 := by exact_mod_cast s5
  grind

theorem kappaC_eq (d : Nat) : kappaC (cls d) =
    (if d % 2 = 0 ∨ oddPart d % 4 = 3 then 1 else if oddPart d % 8 = 1 then 1 / 2 else 1 / 8) *
      ((3 - leg7 d : Int) : Rat) / 2 := by
  unfold kappaC cls
  simp only [Nat.mod_mod_of_dvd _ (show 4 ∣ 8 by decide), Nat.mod_mod, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]

theorem prime_mod7 {p : Nat} (hp : IsPrime p) (h7 : p ≠ 7) : p % 7 ≠ 0 := by
  intro h
  rcases hp.2 7 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

/-- **The first line of (45)**, both equalities, at every prime `p ≡ 3 (mod 4)` other than 7, `p = 3` included:
`Λ(p) = ½(3 - (p/7)) Θ(p)²` and `Λ(2p) = ½(3 - (p/7)) Θ(2p)²`. Weaker in the same way as `kappa_all`. -/
theorem law45_first_line {Λ : Nat → Rat} (hW : Waldspurger45 Λ) (hM : ModSym45 Λ) {p : Nat} (hp : IsPrime p)
    (h4 : p % 4 = 3) (h7 : p ≠ 7) :
    Λ p = ((3 - leg7 p : Int) : Rat) / 2 * (Θ p : Rat) ^ 2 ∧
      Λ (2 * p) = ((3 - leg7 p : Int) : Rat) / 2 * (Θ (2 * p) : Rat) ^ 2 := by
  have hp7 := prime_mod7 hp h7
  have hp2 := hp.1
  constructor
  · rw [kappa_all hW hM hp.sqfree (by omega) hp7, kappaC_eq]
    have : oddPart p = p := by unfold oddPart; simp; omega
    simp only [this, show p % 4 = 3 from h4, or_true, ↓reduceIte]; grind
  · rw [kappa_all hW hM (hp.sqfree_two (by omega)) (by omega) (by omega), kappaC_eq, leg7_two]
    simp only [show 2 * p % 2 = 0 by omega, true_or, ↓reduceIte]; grind

/-! ## Step 5: the second line, from (48) -/

/-- **Quadratic reciprocity at 7** (Ireland and Rosen, Ch. 5, §2, Theorem 1, with Euler's criterion): for a prime
`p ≡ 3 (mod 4)` other than 7, `(7/p) = -(p/7)` and `7^{(p-1)/2} ≡ (7/p) (mod p)`. -/
def Reciprocity7 : Prop := ∀ p : Nat, IsPrime p → p % 4 = 3 → p ≠ 7 → (p : Int) ∣ 7 ^ ((p - 1) / 2) + leg7 p

/-- the exponents of Step 5, with `m = (p - 3)/4`: `6m + 3 = 3 (p - 1)/2` and `(m + 1) + m = (p - 1)/2` -/
theorem step5_exponents {p : Nat} (h4 : p % 4 = 3) :
    6 * ((p - 3) / 4) + 3 = 3 * ((p - 1) / 2) ∧ ((p - 3) / 4 + 1) + (p - 3) / 4 = (p - 1) / 2 := by omega

/-- `(2/p) = -(-1)^m` at `p ≡ 3 (mod 4)` -/
theorem chi2_three_mod4 {p : Nat} (h4 : p % 4 = 3) :
    (if p % 8 = 1 ∨ p % 8 = 7 then (1 : Int) else -1) = -(-1) ^ ((p - 3) / 4) := by
  rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with h | h
  · obtain ⟨k, hk⟩ : ∃ k, (p - 3) / 4 = 2 * k := ⟨(p - 3) / 8, by omega⟩
    rw [hk, neg_one_pow_even]; simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (p - 3) / 4 = 2 * k + 1 := ⟨(p - 3) / 8, by omega⟩
    rw [hk, Int.pow_succ, neg_one_pow_even]; simp [h]

theorem leg7_sign {p : Nat} (h7 : p % 7 ≠ 0) : IsSign (leg7 p) := by
  unfold leg7 IsSign
  by_cases h1 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4
  · simp only [h1, ↓reduceIte, true_or]
  · simp only [h1, h7, ↓reduceIte, or_true]

/-- **Step 5.** (48) for `E^{(-4)}` (or `E^{(-8)}`), after the period algebra of Step 5, reads
`7^{m+1} Z² ≡ 2^{6m+3} L (mod p)` with `L = Λ(p)` (or `Λ(2p)`). Then `Z² ≡ (p/7)(-7)^m L (mod p)`, the second line
of (45): `2^{6m+3} = (2^{(p-1)/2})³ ≡ (2/p) = -(-1)^m` and `7^{m+1} 7^m = 7^{(p-1)/2} ≡ -(p/7)`.

`Reciprocity7` and `SecondSupplement` are proved in `Twists45Proved.lean` (`step5_proved`). `h48` is (48) at this `p`: proved at split `p` in `weights-p-adic.md`, citing Hida–Tilouine and Betina–Hsieh, and
open at inert `p`. The period algebra that turns (48) into `h48` is not formalized.
Weaker: `Z` and `L` are integers standing for their residues mod `p`. -/
theorem step5 (hQR : Reciprocity7) (hS : SecondSupplement) {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 3)
    (h7 : p ≠ 7) {Z L : Int}
    (h48 : (p : Int) ∣ 7 ^ ((p - 3) / 4 + 1) * Z ^ 2 - 2 ^ (6 * ((p - 3) / 4) + 3) * L) :
    (p : Int) ∣ Z ^ 2 - leg7 p * (-7) ^ ((p - 3) / 4) * L := by
  have he := (leg7_sign (prime_mod7 hp h7)).mul_self
  have hq := hQR p hp h4 h7
  have hs := hS p hp (by omega)
  rw [chi2_three_mod4 h4] at hs
  obtain ⟨e1, e2⟩ := step5_exponents h4
  generalize hm : (p - 3) / 4 = m at *
  generalize hT : (2 : Int) ^ ((p - 1) / 2) = T at hs
  have p1 : (2 : Int) ^ (6 * m + 3) = T * T * T := by
    rw [e1, Nat.mul_comm, Int.pow_mul, hT, Int.pow_succ, Int.pow_succ, Int.pow_one]
  have p2 : (7 : Int) ^ ((p - 1) / 2) = 7 ^ (m + 1) * 7 ^ m := by rw [← e2, Int.pow_add]
  have p3 : (-7 : Int) ^ m = (-1) ^ m * 7 ^ m := by rw [← Int.mul_pow]; rfl
  have p4 : (-1 : Int) ^ m * (-1) ^ m = 1 := by rw [← Int.pow_add, ← Nat.two_mul, neg_one_pow_even]
  rw [p2] at hq; rw [p1] at h48
  have hσ3 : (p : Int) ∣ T * T * T - (-(-1) ^ m) := by
    have := dvd_sub_pow hs 3
    rw [show T ^ 3 = T * T * T by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]] at this
    rwa [show (-(-1 : Int) ^ m) ^ 3 = -(-1) ^ m by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; grind] at this
  have r0 : (p : Int) ∣ 7 ^ m * (7 ^ (m + 1) * Z ^ 2 - T * T * T * L) := Int.dvd_mul_of_dvd_right h48
  have hq' : (p : Int) ∣ 7 ^ (m + 1) * 7 ^ m - -leg7 p := by rwa [Int.sub_neg]
  have r1 := dvd_sub_mul (dvd_sub_mul hq' (show (p : Int) ∣ Z ^ 2 - Z ^ 2 from ⟨0, by simp⟩))
    (show (p : Int) ∣ 1 - 1 from ⟨0, by simp⟩)
  have r2 := dvd_sub_mul (show (p : Int) ∣ 7 ^ m - 7 ^ m from ⟨0, by simp⟩)
    (dvd_sub_mul hσ3 (show (p : Int) ∣ L - L from ⟨0, by simp⟩))
  -- 7^m (7^{m+1} Z² - T³ L) ≡ -ε Z² + (-7)^m L, which is -ε times the goal
  have r3 : (p : Int) ∣ (-leg7 p) * (Z ^ 2 - leg7 p * (-7) ^ m * L) := by
    have := Int.dvd_sub (Int.dvd_sub r0 (Int.dvd_sub r1 r2)) (show (p : Int) ∣ 0 from Int.dvd_zero _)
    rw [p3]
    have e : 7 ^ m * (7 ^ (m + 1) * Z ^ 2 - T * T * T * L) -
        ((7 ^ (m + 1) * 7 ^ m * Z ^ 2 * 1 - -leg7 p * Z ^ 2 * 1) -
          (7 ^ m * (T * T * T * L) - 7 ^ m * (-(-1) ^ m * L))) - 0 =
        (-leg7 p) * (Z ^ 2 - leg7 p * ((-1) ^ m * 7 ^ m) * L) := by grind
    rwa [e] at this
  obtain ⟨w, hw⟩ := r3
  exact ⟨-leg7 p * w, by grind⟩

/-! ## Step 6: the third and fourth lines squared -/

/-- At `(p/7) = 1` and odd `m`, `σ = (-7)^{(m-1)/2} (x/7) x/y` with `p = x² + 7y²` has `σ² ≡ (-7)^m (mod p)`:
`((x/7) x/y)² = x²/y² ≡ -7`. Here `σ y ≡ (-7)^{(m-1)/2} t x` with `t = (x/7) = ±1`.
Weaker: `σ` is any integer with `σ y ≡ (-7)^k t x (mod p)`; the choice of `t = (x/7)` does not enter. -/
theorem step6_sigma_odd {p : Nat} (hp : IsPrime p) {x y σ t : Int} {k : Nat} (hxy : x * x + 7 * (y * y) = p)
    (hy : ¬ (p : Int) ∣ y) (ht : IsSign t) (hσ : (p : Int) ∣ σ * y - (-7) ^ k * t * x) :
    (p : Int) ∣ σ ^ 2 - (-7) ^ (2 * k + 1) := by
  have h1 := dvd_sub_mul hσ hσ
  have e1 : (-7 : Int) ^ (2 * k + 1) = (-7) ^ k * (-7) ^ k * (-7) := by
    rw [Int.pow_succ, Nat.two_mul, Int.pow_add]
  have e2 : σ ^ 2 = σ * σ := by rw [Int.pow_succ, Int.pow_one]
  rw [e1, e2]
  generalize (-7 : Int) ^ k = q at h1 ⊢
  have tt := ht.mul_self
  -- σ² y² ≡ q² x² ≡ -7 q² y²
  have h2 : (p : Int) ∣ (y * y) * (σ * σ - q * q * (-7)) := by
    obtain ⟨u, hu⟩ := h1
    refine ⟨u + q * q, ?_⟩
    rw [← hxy] at hu ⊢
    grind
  rcases hp.int_dvd_mul h2 with h | h
  · rcases hp.int_dvd_mul h with h | h <;> exact absurd h hy
  · exact h

/-- the third line squared at `(p/7) = 1`: with `Λ = Θ²` (first line), `Z² ≡ (-7)^m Λ` (second line) and
`σ² ≡ (-7)^m`, `Z² ≡ σ² Θ² (mod p)`. Weaker: `c` stands for `(-7)^m`, and the two congruences are hypotheses. -/
theorem step6_third {p : Int} {Z θ σ c : Int} (h2 : p ∣ Z ^ 2 - c * θ ^ 2) (hσ : p ∣ σ ^ 2 - c) :
    p ∣ Z ^ 2 - σ ^ 2 * θ ^ 2 := by
  obtain ⟨a, ha⟩ := h2; obtain ⟨b, hb⟩ := hσ
  exact ⟨a - b * θ ^ 2, by grind⟩

/-- the fourth line squared at `(p/7) = -1`: with `Λ = 2Θ²` and `σ² ≡ -2(-7)^m` (sqrt-7.md), the fourth line
squared, `Z² ≡ σ² Θ²`, is the second line, `Z² ≡ -(-7)^m Λ`; and both sides of
`Z₄ Θ(2p) ≡ (-1)^{m+1} Z₈ Θ(p)`, squared, are `-2(-7)^m Θ(p)² Θ(2p)²`.
Weaker: `σ² ≡ -2(-7)^m` at `(p/7) = -1`, from sqrt-7.md, is the hypothesis `hσ`. -/
theorem step6_fourth {p : Int} {Z Z' θ θ' σ c s : Int} (hσ : p ∣ σ ^ 2 - (-2) * c) (hs : s * s = 1) :
    (p ∣ Z ^ 2 - σ ^ 2 * θ ^ 2 ↔ p ∣ Z ^ 2 - (-1) * c * (2 * θ ^ 2)) ∧
    (p ∣ Z ^ 2 - (-1) * c * (2 * θ ^ 2) → p ∣ Z' ^ 2 - (-1) * c * (2 * θ' ^ 2) →
      p ∣ (Z * θ') ^ 2 - (s * Z' * θ) ^ 2) := by
  obtain ⟨b, hb⟩ := hσ
  refine ⟨⟨fun ⟨a, ha⟩ => ⟨a + b * θ ^ 2, by grind⟩, fun ⟨a, ha⟩ => ⟨a - b * θ ^ 2, by grind⟩⟩, ?_⟩
  rintro ⟨a, ha⟩ ⟨a', ha'⟩
  exact ⟨a * θ' ^ 2 - a' * θ ^ 2, by
    have : (s * Z' * θ) ^ 2 = Z' ^ 2 * θ ^ 2 := by rw [Int.mul_pow, Int.mul_pow, Int.pow_succ, Int.pow_one]; grind
    rw [this, Int.mul_pow]; grind⟩

/-! ## Step 7: (51) squared -/

/-- `(2/d)` for odd `d`, by `d mod 8` -/
def chi2 (d : Nat) : Int := if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1

/-- `k = ½(3 + (d/7))(3 - (2/d))` of (51) -/
def k51 (d : Nat) : Rat := ((3 + leg7 d : Int) : Rat) * ((3 - chi2 d : Int) : Rat) / 2

/-- **Step 7, the table**: on the four classes of `d ≡ 1 (mod 4)`, `κ = 2(3 + (d/7))/k²`.
Not weaker: an exact check of rationals. -/
theorem step7_table :
    ([1, 29, 17, 5] : List Nat).all (fun d => kappaC (cls d) == 2 * ((3 + leg7 d : Int) : Rat) / k51 d ^ 2) ∧
    (table45.filter (fun row => row.1 % 4 == 1)).map (fun row => (row.1, row.2.2.2.2, k51 row.1)) =
      [(17, 1, 2), (1, 1/2, 4), (5, 1/4, 4), (29, 1/8, 8)] := by
  decide +kernel

theorem kappaC_51 {d : Nat} (h7 : d % 7 ≠ 0) (h41 : d % 4 = 1) :
    kappaC (cls d) = 2 * ((3 + leg7 d : Int) : Rat) / k51 d ^ 2 := by
  have hl := leg7_sign h7
  have ho : d % 8 = 1 ∨ d % 8 = 5 := by omega
  have hc : cls d = (false, d % 8, leg7 d) := by
    unfold cls oddPart; simp [show d % 2 ≠ 0 by omega]
  rw [hc]; unfold k51 chi2
  rcases ho with h | h <;> rcases hl with l | l <;> rw [h, l] <;> simp <;> decide +kernel

/-- **Step 7, the L-value form of (51) squared**: `Λ(d) = 2(3 + (d/7))/k² · Θ(d)²` at every squarefree
`d ≡ 1 (mod 4)` prime to 7. Weaker in the same way as `kappa_all`. -/
theorem law51_lvalue {Λ : Nat → Rat} (hW : Waldspurger45 Λ) (hM : ModSym45 Λ) {d : Nat} (hs : Sqfree d)
    (hd : 0 < d) (h7 : d % 7 ≠ 0) (h41 : d % 4 = 1) :
    Λ d = 2 * ((3 + leg7 d : Int) : Rat) / k51 d ^ 2 * (Θ d : Rat) ^ 2 := by
  rw [kappa_all hW hM hs hd h7, kappaC_51 h7 h41]

/-- **The square-root identity for `B(1, p)`** of sqrt-7.md, open: `L(ψ ⊗ (·/p), 1) =
½(3 + (p/7)) (2π/√7)(Ω/√p) B(1, p)²`, read as `Λ(p) = ½(3 + (p/7)) B(1, p)²`. -/
def SquareRoot51 (Λ B : Nat → Rat) : Prop :=
  ∀ p : Nat, IsPrime p → p % 4 = 1 → p ≠ 7 → Λ p = ((3 + leg7 p : Int) : Rat) / 2 * B p ^ 2

/-- **(51) squared, assuming the square-root identity**: `B(1, p)² = D(p)²/k²` with `D(p) = 2Θ(p)`, at every prime
`p ≡ 1 (mod 4)` other than 7. Conversely, (51) squared at `p` gives the identity at `p`.
Weaker: `B` is any function; the square-root identity is the hypothesis `SquareRoot51`, which is open. -/
theorem law51_squared {Λ B : Nat → Rat} (hW : Waldspurger45 Λ) (hM : ModSym45 Λ) {p : Nat} (hp : IsPrime p)
    (h41 : p % 4 = 1) (h7 : p ≠ 7) :
    (SquareRoot51 Λ B → B p ^ 2 = (2 * (Θ p : Rat)) ^ 2 / k51 p ^ 2) ∧
    (B p ^ 2 = (2 * (Θ p : Rat)) ^ 2 / k51 p ^ 2 → Λ p = ((3 + leg7 p : Int) : Rat) / 2 * B p ^ 2) := by
  have hp7 := prime_mod7 hp h7
  have hp2 := hp.1
  have hL := law51_lvalue hW hM hp.sqfree (by omega) hp7 h41
  have hl := leg7_sign hp7
  have hk : k51 p ≠ 0 := by
    unfold k51 chi2; rcases hl with l | l <;> rw [l] <;> split <;> decide +kernel
  have h3 : ((3 + leg7 p : Int) : Rat) ≠ 0 := by rcases hl with l | l <;> rw [l] <;> decide +kernel
  refine ⟨fun hR => ?_, fun h => ?_⟩
  · have := hR p hp h41 h7
    rw [hL] at this
    grind
  · rw [hL, h]; grind

end ThetaLaws.Ternary
