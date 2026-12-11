import ThetaLaws.Eisenstein

/-!
# Residues mod 4 and mod 8

The phase `η = (-1)^x i` of the expansion and the weights `(-2/Nβ)` of `E'`. The weights depend only on the
residues of `p, j, k, x` mod 8, so each claim reduces to a table over those residues, checked by `decide`.
-/

namespace ThetaLaws

open ZW

/-! ## Congruence mod `n` of sums and products -/

theorem emod_add {n a b c d : Int} (h1 : a % n = b % n) (h2 : c % n = d % n) :
    (a + c) % n = (b + d) % n := by
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

theorem emod_sub {n a b c d : Int} (h1 : a % n = b % n) (h2 : c % n = d % n) :
    (a - c) % n = (b - d) % n := by
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

theorem emod_mul {n a b c d : Int} (h1 : a % n = b % n) (h2 : c % n = d % n) :
    (a * c) % n = (b * d) % n := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

theorem emod_neg {n a b : Int} (h : a % n = b % n) : (-a) % n = (-b) % n := by
  have := emod_sub (show (0 : Int) % n = 0 % n from rfl) h
  simpa using this

/-- prove `e % n = e' % n`, where `e'` is `e` with variables replaced by their residues -/
macro "emod_congr" : tactic =>
  `(tactic| repeat' first | apply emod_add | apply emod_sub | apply emod_mul | apply emod_neg | omega)

/-! ## The characters -/

/-- `(-1)^x` for an integer `x` -/
def negOnePow (x : Int) : Int := if x % 2 = 0 then 1 else -1

/-- `χ₋₄(n) = (-1/n)`: `+1` for `n ≡ 1`, `-1` for `n ≡ 3 (mod 4)`, 0 for even `n` -/
def chi4 (n : Int) : Int := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- `χ₋₈(n) = (-2/n)`: `+1` for `n ≡ 1, 3`, `-1` for `n ≡ 5, 7 (mod 8)`, 0 for even `n` -/
def chi8 (n : Int) : Int :=
  if n % 8 = 1 ∨ n % 8 = 3 then 1 else if n % 8 = 5 ∨ n % 8 = 7 then -1 else 0

theorem chi4_congr {a b : Int} (h : a % 4 = b % 4) : chi4 a = chi4 b := by
  unfold chi4; rw [h]

theorem chi8_congr {a b : Int} (h : a % 8 = b % 8) : chi8 a = chi8 b := by
  unfold chi8; rw [h]

theorem odd_mul {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]; decide

/-- `χ₋₄` is multiplicative on odd integers -/
theorem chi4_mul {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) : chi4 (a * b) = chi4 a * chi4 b := by
  have h : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Int.mul_emod a b 4
  have ha' : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by omega
  unfold chi4
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rw [h, ha', hb'] <;> decide

/-! ## The phase (statement 5) -/

/-- `i^s` as a Gaussian integer `(re, im)` -/
def ipow (s : Int) : Int × Int :=
  if s % 4 = 0 then (1, 0) else if s % 4 = 1 then (0, 1) else if s % 4 = 2 then (-1, 0) else (0, -1)

/-- For `x ≡ 2 (mod 3)`, `s = (2x - 1)/3` is an odd integer, and `s ≡ 1 (mod 4)` exactly when `x` is even. -/
theorem phase_exponent (x : Int) (hx : x % 3 = 2) :
    (2 * x - 1) % 3 = 0 ∧ ((2 * x - 1) / 3) % 2 = 1 ∧ (((2 * x - 1) / 3) % 4 = 1 ↔ x % 2 = 0) := by
  omega

/-- `i^{(2x-1)/3} = (-1)^x i = η`, the extra phase of odd `m` in the Poisson bullets -/
theorem phase_eta (x : Int) (hx : x % 3 = 2) : ipow ((2 * x - 1) / 3) = (0, negOnePow x) := by
  have h := phase_exponent x hx
  unfold ipow negOnePow
  by_cases he : x % 2 = 0
  · have : (2 * x - 1) / 3 % 4 = 1 := h.2.2.2 he
    simp [this, he]
  · have h3 : (2 * x - 1) / 3 % 4 = 3 := by omega
    simp [h3, he]

/-- `2x - 1 ≡ 1 (mod 4)` exactly when `x` is odd -/
theorem two_x_sub_one (x : Int) : (2 * x - 1) % 4 = 1 ↔ x % 2 = 1 := by omega

/-- so `χ₋₄(2x - 1) = -(-1)^x` -/
theorem chi4_two_x_sub_one (x : Int) : chi4 (2 * x - 1) = -negOnePow x := by
  unfold chi4 negOnePow
  by_cases h : x % 2 = 0
  · have : (2 * x - 1) % 4 = 3 := by omega
    simp [this, h]
  · have : (2 * x - 1) % 4 = 1 := by omega
    simp [this, h]

/-! ## The weights `(-2/Nβ)` (statement 4) -/

set_option synthInstance.maxSize 4000 in
/-- the table for `β = (pj + kx) + kω`, over residues mod 8 -/
theorem chi8_table_line : ∀ p : Nat, p < 8 → ∀ j : Nat, j < 8 → ∀ k : Nat, k < 8 → ∀ x : Nat, x < 8 →
    (p : Int) % 2 = 1 → (j : Int) % 2 = 1 →
    ((k : Int) % 8 = 0 → chi8 (norm ⟨(p : Int) * j + k * x, k⟩) = 1) ∧
    ((k : Int) % 8 = 4 → chi8 (norm ⟨(p : Int) * j + k * x, k⟩) = -1) ∧
    ((k : Int) % 4 = 2 →
      chi8 (norm ⟨(p : Int) * j + k * x, k⟩) = -chi4 ((k : Int) / 2 * j * p * (2 * x - 1))) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- the table for `β = (j - kp) + kpω`, over residues mod 8 -/
theorem chi8_table_one : ∀ p : Nat, p < 8 → ∀ j : Nat, j < 8 → ∀ k : Nat, k < 8 →
    (p : Int) % 2 = 1 → (j : Int) % 2 = 1 →
    ((k : Int) % 8 = 0 → chi8 (norm ⟨(j : Int) - k * p, (k : Int) * p⟩) = 1) ∧
    ((k : Int) % 8 = 4 → chi8 (norm ⟨(j : Int) - k * p, (k : Int) * p⟩) = -1) ∧
    ((k : Int) % 4 = 2 → chi8 (norm ⟨(j : Int) - k * p, (k : Int) * p⟩) = -chi4 ((k : Int) / 2 * j * p)) := by
  decide +kernel

/-- `(-2/Nβ)` on the line `λ = x + ω`, `β = p(j + k(x + ω)/p) = (pj + kx) + kω`, `p` and `j` odd: `+1` for
`8 ∣ k`, `-1` for `k ≡ 4 (mod 8)`, and `-(-1/(k/2) j p (2x - 1))` for `k ≡ 2 (mod 4)`. -/
theorem chi8_line (p j k x : Int) (hp : p % 2 = 1) (hj : j % 2 = 1) :
    (k % 8 = 0 → chi8 (norm ⟨p * j + k * x, k⟩) = 1) ∧
    (k % 8 = 4 → chi8 (norm ⟨p * j + k * x, k⟩) = -1) ∧
    (k % 4 = 2 → chi8 (norm ⟨p * j + k * x, k⟩) = -chi4 (k / 2 * j * p * (2 * x - 1))) := by
  have T := chi8_table_line (p % 8).toNat (by omega) (j % 8).toNat (by omega) (k % 8).toNat (by omega)
    (x % 8).toNat (by omega)
  have ep : ((p % 8).toNat : Int) = p % 8 := by omega
  have ej : ((j % 8).toNat : Int) = j % 8 := by omega
  have ek : ((k % 8).toNat : Int) = k % 8 := by omega
  have ex : ((x % 8).toNat : Int) = x % 8 := by omega
  rw [ep, ej, ek, ex] at T
  have hN : chi8 (norm ⟨p * j + k * x, k⟩) = chi8 (norm ⟨p % 8 * (j % 8) + k % 8 * (x % 8), k % 8⟩) := by
    apply chi8_congr; simp only [norm]; emod_congr
  have hc : chi4 (k / 2 * j * p * (2 * x - 1)) = chi4 (k % 8 / 2 * (j % 8) * (p % 8) * (2 * (x % 8) - 1)) := by
    apply chi4_congr; emod_congr
  rw [hN, hc]
  have T' := T (by omega) (by omega)
  exact ⟨fun _ => T'.1 (by omega), fun _ => T'.2.1 (by omega), fun _ => T'.2.2 (by omega)⟩

/-- `(-2/Nβ)` on the line `λ = 1`, `β = j + kp(ω - 1) = (j - kp) + kpω`: the same with `2x - 1` replaced by 1 -/
theorem chi8_one (p j k : Int) (hp : p % 2 = 1) (hj : j % 2 = 1) :
    (k % 8 = 0 → chi8 (norm ⟨j - k * p, k * p⟩) = 1) ∧
    (k % 8 = 4 → chi8 (norm ⟨j - k * p, k * p⟩) = -1) ∧
    (k % 4 = 2 → chi8 (norm ⟨j - k * p, k * p⟩) = -chi4 (k / 2 * j * p)) := by
  have T := chi8_table_one (p % 8).toNat (by omega) (j % 8).toNat (by omega) (k % 8).toNat (by omega)
  have ep : ((p % 8).toNat : Int) = p % 8 := by omega
  have ej : ((j % 8).toNat : Int) = j % 8 := by omega
  have ek : ((k % 8).toNat : Int) = k % 8 := by omega
  rw [ep, ej, ek] at T
  have hN : chi8 (norm ⟨j - k * p, k * p⟩) = chi8 (norm ⟨j % 8 - k % 8 * (p % 8), k % 8 * (p % 8)⟩) := by
    apply chi8_congr; simp only [norm]; emod_congr
  have hc : chi4 (k / 2 * j * p) = chi4 (k % 8 / 2 * (j % 8) * (p % 8)) := by
    apply chi4_congr; emod_congr
  rw [hN, hc]
  have T' := T (by omega) (by omega)
  exact ⟨fun _ => T'.1 (by omega), fun _ => T'.2.1 (by omega), fun _ => T'.2.2 (by omega)⟩

/-- the controls: at `p = j = 1`, `k = 2`, `x = 0`, `β = 1 + 2ω` has norm 3, and dropping the minus sign or
writing `2x + 1` for `2x - 1` gives the wrong sign -/
theorem chi8_line_control :
    chi8 (norm ⟨1, 2⟩) = -chi4 (2 / 2 * 1 * 1 * (2 * 0 - 1)) ∧
      chi8 (norm ⟨1, 2⟩) ≠ chi4 (2 / 2 * 1 * 1 * (2 * 0 - 1)) ∧
      chi8 (norm ⟨1, 2⟩) ≠ -chi4 (2 / 2 * 1 * 1 * (2 * 0 + 1)) := by
  decide

/-- For `k ≡ 2 (mod 4)` on the line `λ = x + ω`, `(-2/Nβ) = (-1/p) (-1)^x (-1/(k/2) j)`: the factor
`(-1/p) η` of `α'` once `i` is split off `η = (-1)^x i`. -/
theorem chi8_line_eta (p j k x : Int) (hp : p % 2 = 1) (hj : j % 2 = 1) (hk : k % 4 = 2) :
    chi8 (norm ⟨p * j + k * x, k⟩) = chi4 p * negOnePow x * chi4 (k / 2 * j) := by
  rw [(chi8_line p j k x hp hj).2.2 hk]
  have hc : (k / 2) % 2 = 1 := by omega
  have hcj := odd_mul hc hj
  have hcjp := odd_mul hcj hp
  have hx : (2 * x - 1) % 2 = 1 := by omega
  rw [chi4_mul hcjp hx, chi4_mul hcj hp, chi4_two_x_sub_one]
  grind

/-- and on the line `λ = 1`, with `x = 1` there -/
theorem chi8_one_eta (p j k : Int) (hp : p % 2 = 1) (hj : j % 2 = 1) (hk : k % 4 = 2) :
    chi8 (norm ⟨j - k * p, k * p⟩) = chi4 p * negOnePow 1 * chi4 (k / 2 * j) := by
  rw [(chi8_one p j k hp hj).2.2 hk]
  have hc : (k / 2) % 2 = 1 := by omega
  have hcj := odd_mul hc hj
  rw [chi4_mul hcj hp]
  simp only [negOnePow]
  grind

end ThetaLaws
