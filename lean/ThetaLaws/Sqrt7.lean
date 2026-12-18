/-!
# Law (176): the `L` line over `ℚ(√-7)` at every character

Core Lean only, no Mathlib. `proofs/sqrt-7-lines.md`. Let `n` be odd and squarefree with every prime split in
`K = ℚ(√-7)`, `b² ≡ -7 (mod 16n²)`, `τ = (b + √-7)/(8n²)` and `√-7 ≡ b (mod q)`. For `u ∈ (ℤ/n)*` the line has
`m = ∏_{p ∤ u - 1} p`, `n' = n/m`, `h ≡ (1 + u)/(1 - u) (mod m)` odd, `x = 7x'` odd with `x ≡ bh (mod m)`,
`𝔟 = mℤ + n'(x + √-7)/2 ℤ` and `z = n'(x + √-7)/(2m)`. Elements of `O_K` are `(a + c√-7)/2` with `a ≡ c (mod 2)`.

* `line_member`: `β = mj + kn'(x + √-7)/2` has `a = 2mj + kn'x`, `c = kn'`, and `m ∣ a(1 - u) - cb(1 + u)`, the
  condition `β̄/β ≡ u (mod q)` at the primes of `m`.
* `line_norm`: with `β₀ = (b + √-7)/2` and `b² + 7 = 16n²c`, `α = t(b + √-7) - 4nM` has
  `N(α) = (tb - 4nM)² + 7t² = 8n(2nct² - bMt + 2nM²)`, so `N(α/2) = 2n N(γ)` with `N(γ) = 2nct² - bMt + 2nM²`.
* `line_phase`: with `x'b + h ≡ 0 (mod 2m)`, `2m ∣ n'x' N(γ) - hn'tM`, so the phase `e(-hn'tM/(2m))` of the Poisson
  step is `e(-n'x N(γ)/(14m))`, that of `conj Θ(z/7)`.
* `line_weight`: `ε(β) = (a/7)` and `(2mj + kn'x/7) = (j/7)` at `7 ∣ x` and `(m/7) = 1`.
* `gauss_sq`, `gauss_dilate`, `chi_sum`: `g = Σ_r (r/7) X^r` has `g² = -7 + Φ₇` mod `X⁷ - 1`, and `g(X^ν) = (ν/7) g`,
  so `Σ_r (r/7) ζ^{νr} = (ν/7) g` with `g² = -7`; and `Σ_{r mod 7} (r/7) = 0`, which cancels Hecke's correction.
* `expansion_coeffs`: `Θ(w) = Σ_{γ ∈ O_K} e(Nγ w)` has `r(N) = 2 Σ_{d ∣ N} (d/7)` for `N ≤ 300`, the coefficient of
  `e(Nz/7)` in `(√7/(2π)) Σ (j/7)/(j + kz)`.
* `exponent_line`, `exponent_rvy`: the constants `(7^{1/4}/√2) n/π` per line and `π/(28^{1/4} n)` in the sum, and
  Rodriguez Villegas and Yang's `κ` at `k = 0`, `D = 7`, `D₁ = 1`.

Hecke's limit, the Gauss sum's sign `g = i√7`, Lipschitz's formula, Poisson summation, the cancellation of the `β`
and `(k, l)` that share a prime with `n`, and Dirichlet's `r(N)` past 300 stay hypotheses.
-/

namespace ThetaLaws.Sqrt7

/-- **Membership.** With `h(1 - u) = 1 + u + mA` and `x = bh + mB`, `m ∣ a(1 - u) - cb(1 + u)` for
`a = 2mj + kn'x`, `c = kn'`. -/
theorem line_member {m n' u b h x j k A B : Int} (hh : h * (1 - u) = 1 + u + m * A) (hx : x = b * h + m * B) :
    ((2 * m * j + k * n' * x) * (1 - u) - k * n' * b * (1 + u)) % m = 0 := by
  have e : (2 * m * j + k * n' * x) * (1 - u) - k * n' * b * (1 + u) =
      m * (2 * j * (1 - u) + k * n' * b * A + k * n' * B * (1 - u)) := by
    rw [hx]
    have : k * n' * (b * h + m * B) * (1 - u) = k * n' * b * (h * (1 - u)) + m * (k * n' * B * (1 - u)) := by
      grind
    rw [Int.add_mul, this, hh]; grind
  rw [e]; exact Int.mul_emod_right _ _

/-- **The norm.** With `b² + 7 = 16n²c`, `(tb - 4nM)² + 7t² = 8n(2nct² - bMt + 2nM²)`. -/
theorem line_norm {n b c M t : Int} (hc : b * b + 7 = 16 * n * n * c) :
    (t * b - 4 * n * M) * (t * b - 4 * n * M) + 7 * t * t =
      8 * n * (2 * n * c * t * t - b * M * t + 2 * n * M * M) := by
  have e : (t * b - 4 * n * M) * (t * b - 4 * n * M) + 7 * t * t =
      t * t * (b * b + 7) - 8 * n * b * M * t + 16 * n * n * M * M := by grind
  rw [e, hc]; grind

/-- **The phase.** With `n = mn'` and `x'b + h = 2mR`, `2m ∣ n'x' N(γ) - hn'tM` for
`N(γ) = 2nct² - bMt + 2nM²`. -/
theorem line_phase {m n' x' b h c M t R : Int} (hR : x' * b + h = 2 * m * R) :
    (n' * x' * (2 * (m * n') * c * t * t - b * M * t + 2 * (m * n') * M * M) - h * n' * t * M) % (2 * m) = 0 := by
  have e : n' * x' * (2 * (m * n') * c * t * t - b * M * t + 2 * (m * n') * M * M) - h * n' * t * M =
      2 * m * (n' * n' * x' * c * t * t + n' * n' * x' * M * M) - n' * t * M * (x' * b + h) := by grind
  rw [e, hR]
  have : 2 * m * (n' * n' * x' * c * t * t + n' * n' * x' * M * M) - n' * t * M * (2 * m * R) =
      2 * m * (n' * n' * x' * c * t * t + n' * n' * x' * M * M - n' * t * M * R) := by grind
  rw [this]; exact Int.mul_emod_right _ _

/-- `(a/7)` -/
def leg7 (a : Int) : Int :=
  if a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4 then 1 else if a % 7 = 0 then 0 else -1

/-- **The weight.** At `7 ∣ x` and `m ≡ 1, 2, 4 (mod 7)`, `(2mj + kn'x/7) = (j/7)`. -/
theorem line_weight {m n' j k x : Int} (hm : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) (hx : x % 7 = 0) :
    leg7 (2 * m * j + k * n' * x) = leg7 j := by
  have e : (2 * m * j + k * n' * x) % 7 = (2 * m * j) % 7 := by
    obtain ⟨X, rfl⟩ : ∃ X, x = 7 * X := ⟨x / 7, by omega⟩
    have : 2 * m * j + k * n' * (7 * X) = 2 * m * j + 7 * (k * n' * X) := by grind
    rw [this]; omega
  have hmj := Int.mul_emod (2 * m) j 7
  have h2m : (2 * m) % 7 = 2 ∨ (2 * m) % 7 = 4 ∨ (2 * m) % 7 = 1 := by omega
  have hj7 : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
  unfold leg7
  rw [e]
  rcases h2m with h2 | h2 | h2 <;> rcases hj7 with hj | hj | hj | hj | hj | hj | hj <;> rw [h2, hj] at hmj <;>
    split <;> split <;> omega

/-! ## The Gauss sum of `χ₋₇` in `ℤ[X]/(X⁷ - 1)` -/

/-- `(r/7)` on `ℕ` -/
def legN (d : Nat) : Int := leg7 d

/-- `g = Σ_r (r/7) X^r` -/
def gauss : List Int := (List.range 7).map legN

/-- the product in `ℤ[X]/(X⁷ - 1)` -/
def cmul (f g : List Int) : List Int :=
  (List.range 7).map fun i => (List.range 7).foldl (fun acc r => acc + f.getD r 0 * g.getD ((i + 7 - r) % 7) 0) 0

/-- `f(X^ν)` in `ℤ[X]/(X⁷ - 1)` -/
def dilate (ν : Nat) (f : List Int) : List Int :=
  (List.range 7).map fun s => (List.range 7).foldl (fun acc r => if ν * r % 7 = s then acc + f.getD r 0 else acc) 0

/-- **`g² = -7 + Φ₇`**, so `g² = -7` at a primitive 7th root of unity. -/
theorem gauss_sq : cmul gauss gauss = [-6, 1, 1, 1, 1, 1, 1] := by decide

/-- **`g(X^ν) = (ν/7) g`**, so `Σ_r (r/7) ζ^{νr} = (ν/7) g`. -/
theorem gauss_dilate : ∀ ν : Fin 7, dilate ν.val gauss = gauss.map (legN ν.val * ·) := by decide

/-- `Σ_{r mod 7} (r/7) = 0`: Hecke's correction, the same at every class, cancels. -/
theorem chi_sum : gauss.foldl (· + ·) 0 = 0 := by decide

/-! ## The expansion, coefficient by coefficient -/

/-- the number of `γ = (a + c√-7)/2 ∈ O_K` with `Nγ = N`, for `N ≤ 300` -/
def reps (N : Nat) : Int :=
  ((List.range 36).flatMap fun a => (List.range 14).map fun c => (a, c)).foldl
    (fun acc ac => if (ac.1 + ac.2) % 2 = 0 ∧ ac.1 * ac.1 + 7 * ac.2 * ac.2 = 4 * N then
      acc + (if ac.1 = 0 then 1 else 2) * (if ac.2 = 0 then 1 else 2) else acc) 0

/-- `2 Σ_{d ∣ N} (d/7)` -/
def divSum (N : Nat) : Int :=
  2 * ((List.range (N + 1)).filter fun d => d ≠ 0 ∧ N % d = 0).foldl (fun acc d => acc + legN d) 0

/-- every `1 ≤ N ≤ top` -/
def checkExpansion (top : Nat) : Bool := (List.range top).all fun i => reps (i + 1) == divSum (i + 1)

/-- **The expansion.** `Σ_j (j/7)/(j + w) = (2π/√7) Σ_{ν ≥ 1} (ν/7) e(νw/7)` by Lipschitz and the Gauss sum, the
`k = 0` term is `2L(1, χ₋₇) = 2π/√7`, and `±k` agree; so `Σ (j/7)/(j + kz) = (2π/√7) Θ(z/7)` as the coefficients
agree, for `N ≤ 300`. -/
theorem expansion_coeffs : checkExpansion 300 = true := by decide +kernel

/-! ## The constants, as exponents of 2 and 7 in quarters -/

/-- `T_u = (√2/7^{1/4})(n/m) conj Θ(z/7)` and `E(𝔟) = (2π/(√7 m)) conj Θ(z/7)` give `T_u = (7^{1/4}/√2)(n/π) E(𝔟)`:
exponents `(2 - 4, -1 + 2)`. Then `L = ½ Σ φ(u) E = (√2/7^{1/4})(π/(2n)) |θ_φ|²`: `(-4 + 2, -1) = (-2, -1)`, that of
`28^{-1/4} = 2^{-2/4} 7^{-1/4}`. -/
theorem exponent_line : ((2 : Int) - 4, (-1 : Int) + 2) = (-2, 1) ∧ ((-4 : Int) + 2, (-1 : Int)) = (-2, -1) := by
  decide

/-- Rodriguez Villegas and Yang's `κ = 2^{s - 3/2} π^{k+1} (D₂/D₁)^{(2k+1)/4}/(k! |d|^{2k+1} √D)` at `s = 1`, `k = 0`,
`D = D₂ = 7`, `D₁ = 1`: exponents `(4s - 6, 1 - 2) = (-2, -1)` in quarters, those of `28^{-1/4}`. -/
theorem exponent_rvy : ((4 : Int) * 1 - 6, (1 : Int) - 2) = (-2, -1) := by decide

end ThetaLaws.Sqrt7
