import ThetaLaws.Sqrt7

/-!
# Law (177): the `L` line over the five fields of class number 1 where 2 is inert

Core Lean only, no Mathlib. `proofs/inert-2-lines.md`. Let `d = 11, 19, 43, 67` or `163`, `K = ℚ(√-d)`, `n` odd and
squarefree with every prime split in `K`, `b² ≡ -d (mod 4n²)`, `τ = (b + √-d)/(16n²)` and `√-d ≡ b (mod q)`. For
`u ∈ (ℤ/n)*` the line has `m = ∏_{p ∤ u - 1} p`, `n' = n/m`, `h ≡ (1 + u)/(1 - u) (mod m)` odd, `x = dx'` odd with
`x ≡ bh (mod m)`, `𝔟 = mℤ + n'(x + √-d)/2 ℤ` and `z = n'(x + √-d)/(2m)`. Elements of `O_K` are `(a + c√-d)/2` with
`a ≡ c (mod 2)`.

* `line_member`: that of (176), which does not use `d`.
* `ideal_mul`: with `β₀ = (b + √-d)/2` and `b² + d = 4n²c`, `ωβ₀ = ((b + 1)/2) β₀ - n²c` for `ω = (1 + √-d)/2`,
  so `nℤ + β₀ℤ` is an ideal, of norm `n`.
* `line_norm`: `α = t(b + √-d) - 2nM` has `N(α) = (tb - 2nM)² + dt² = 4n(nct² - bMt + nM²)`, so `α/2 = μγ` with
  `N(γ) = nct² - bMt + nM²` and `γ` over `O_K` once.
* `line_phase`: the Poisson step over odd `k, l` with weights `(-4/k)(-4/l) = (-1)^t` sums over `L = (k + l)/2` in
  its class mod `2m`, `L ≡ -hn't (mod m)` and `L ≡ 1 + t (mod 2)`. With `x'b + h ≡ 0 (mod m)`, `2m` divides
  `ML + mt + n'x' N(γ)`, so the phase `(-1)^t e(ML/(2m))` is `e(-n'x N(γ)/(2dm))`, that of `conj Θ(z/d)`.
  `line_phase_sign`: without `(-1)^t` it fails.
* `leg_mul`, `line_weight`: the Legendre symbol by Euler's criterion is completely multiplicative mod each `d`, so
  `ε(β) = (2a/d)` at `a = 2mj + kn'x` is `(4mj/d) = (j/d)` when `d ∣ x` and `(m/d) = 1`.
* `gauss_sq`, `chi_sum`: `g = Σ_r (r/d) X^r` has `g² = -d + Σ_s X^s` mod `X^d - 1`, so `g² = -d` at a primitive
  `d`th root of unity; with `leg_mul`, `g(X^ν) = (ν/d) g`; and `Σ_{r mod d} (r/d) = 0`, which cancels Hecke's
  correction.
* `expansion_coeffs`: `Θ(w) = Σ_{γ ∈ O_K} e(Nγ w)` has `r(N) = 2 Σ_{δ ∣ N} (δ/d)` for `N ≤ 300`, the coefficient of
  `e(Nz/d)` in `(√d/(2π)) Σ (j/d)/(j + kz)`.
* `exponent_line`: the constants `n/(m d^{1/4})` of the Poisson step, `d^{1/4} n/(2π)` per line and
  `π/(d^{1/4} n)` in the sum.

Hecke's limit, the Gauss sum's sign `g = i√d`, Lipschitz's formula, Poisson summation, `(m/d) = 1` by quadratic
reciprocity, the cancellation of the `β` and `(k, l)` that share a prime with `n`, and Dirichlet's `r(N)` past 300
stay hypotheses.
-/

namespace ThetaLaws.Inert2

/-- **Membership**, as for (176). -/
theorem line_member {m n' u b h x j k A B : Int} (hh : h * (1 - u) = 1 + u + m * A) (hx : x = b * h + m * B) :
    ((2 * m * j + k * n' * x) * (1 - u) - k * n' * b * (1 + u)) % m = 0 :=
  ThetaLaws.Sqrt7.line_member hh hx

/-- **The ideal.** With `β = (a + c√-d)/2` written `(a, c)`, `2ωβ₀ = (b - d, b + 1)` is `(b + 1)β₀ - 2n²c`, so
`ωβ₀ = ((b + 1)/2) β₀ - n²c`; and `2ωn = (2n, 2n)` is `2nβ₀ - n(b - 1)`. -/
theorem ideal_mul {n b c d : Int} (hc : b * b + d = 4 * n * n * c) :
    1 * b - d * (1 * 1) = (b + 1) * b - 4 * n * n * c ∧ 1 * 1 + b * 1 = (b + 1) * 1 ∧
      1 * (2 * n) - d * (1 * 0) = 2 * n * b - 2 * n * (b - 1) ∧ 1 * 0 + 2 * n * 1 = 2 * n * 1 := by
  refine ⟨?_, by grind, by grind, by grind⟩
  have : (b + 1) * b - 4 * n * n * c = b - d := by rw [← hc]; grind
  rw [this]; grind

/-- **The norm.** With `b² + d = 4n²c`, `(tb - 2nM)² + dt² = 4n(nct² - bMt + nM²)`. -/
theorem line_norm {n b c d M t : Int} (hc : b * b + d = 4 * n * n * c) :
    (t * b - 2 * n * M) * (t * b - 2 * n * M) + d * t * t = 4 * n * (n * c * t * t - b * M * t + n * M * M) := by
  have e : (t * b - 2 * n * M) * (t * b - 2 * n * M) + d * t * t =
      t * t * (b * b + d) - 4 * n * b * M * t + 4 * n * n * M * M := by grind
  rw [e, hc]; grind

theorem even_mul_succ (t : Int) : (t * (t + 1)) % 2 = 0 := by
  obtain ⟨k, hk | hk⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
  · have : t * (t + 1) = 2 * (k * (2 * k + 1)) := by subst hk; grind
    rw [this]; exact Int.mul_emod_right _ _
  · have : t * (t + 1) = 2 * ((2 * k + 1) * (k + 1)) := by subst hk; grind
    rw [this]; exact Int.mul_emod_right _ _

theorem odd_mul {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]; decide

/-- **The phase.** With `n = mn'`, `L = -hn't + mA`, `L ≡ 1 + t (mod 2)` and `x'b + h = mR`, and `m, n', x', b, h, c`
odd, `2m ∣ ML + mt + n'x' N(γ)` for `N(γ) = nct² - bMt + nM²`. -/
theorem line_phase {m n' x' b h c M t L A R : Int} (hL : L = -(h * n' * t) + m * A) (hR : x' * b + h = m * R)
    (hm : m % 2 = 1) (hn : n' % 2 = 1) (hx : x' % 2 = 1) (hb : b % 2 = 1) (hh : h % 2 = 1) (hc : c % 2 = 1)
    (hpar : L % 2 = (1 + t) % 2) :
    (M * L + m * t + n' * x' * ((m * n') * c * t * t - b * M * t + (m * n') * M * M)) % (2 * m) = 0 := by
  -- R is even: x'b + h is even and m is odd
  have hR2 : R % 2 = 0 := by
    have h1 := odd_mul hx hb
    have h2 : (m * R) % 2 = R % 2 := by rw [Int.mul_emod, hm]; omega
    omega
  -- A is odd: hn't ≡ t and mA ≡ A (mod 2)
  have hA2 : A % 2 = 1 := by
    have h1 : (h * n' * t) % 2 = t % 2 := by rw [Int.mul_emod, odd_mul hh hn]; omega
    have h2 : (m * A) % 2 = A % 2 := by rw [Int.mul_emod, hm]; omega
    omega
  obtain ⟨ρ, rfl⟩ : ∃ ρ, R = 2 * ρ := ⟨R / 2, by omega⟩
  obtain ⟨α, rfl⟩ : ∃ α, A = 2 * α + 1 := ⟨A / 2, by omega⟩
  have hs := odd_mul (odd_mul (odd_mul hn hn) hx) hc
  have hw := odd_mul (odd_mul hn hn) hx
  obtain ⟨S, hS⟩ : ∃ S, n' * n' * x' * c = 2 * S + 1 := ⟨(n' * n' * x' * c) / 2, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, n' * n' * x' = 2 * W + 1 := ⟨(n' * n' * x') / 2, by omega⟩
  have hxb : x' * b = m * (2 * ρ) - h := by omega
  have e1 : M * L + m * t + n' * x' * ((m * n') * c * t * t - b * M * t + (m * n') * M * M) =
      M * L + m * t + m * (n' * n' * x' * c) * t * t - n' * t * M * (x' * b) + m * (n' * n' * x') * M * M := by
    grind
  have e2 : M * L + m * t + m * (2 * S + 1) * t * t - n' * t * M * (m * (2 * ρ) - h) + m * (2 * W + 1) * M * M =
      (2 * m) * (-(n' * t * M * ρ) + α * M + S * t * t + W * M * M) +
        m * (t * (t + 1) + M * (M + 1)) := by
    rw [hL]; grind
  have hev : (t * (t + 1) + M * (M + 1)) % 2 = 0 := by
    have := even_mul_succ t; have := even_mul_succ M; omega
  obtain ⟨P, hP⟩ : ∃ P, t * (t + 1) + M * (M + 1) = 2 * P := ⟨(t * (t + 1) + M * (M + 1)) / 2, by omega⟩
  rw [e1, hS, hW, hxb, e2, hP]
  have : (2 * m) * (-(n' * t * M * ρ) + α * M + S * t * t + W * M * M) + m * (2 * P) =
      (2 * m) * (-(n' * t * M * ρ) + α * M + S * t * t + W * M * M + P) := by grind
  rw [this]; exact Int.mul_emod_right _ _

/-- **The sign is needed.** Without `(-1)^t`, from the weights `(-4/k)(-4/l)`, the phase fails: at `m = 3`,
`n' = x' = b = c = t = 1`, `h = 5`, `M = 0`, `A = -3` and `R = 2` the hypotheses of `line_phase` hold, and
`ML + n'x' N(γ) ≡ 3 (mod 6)`. -/
theorem line_phase_sign :
    let m : Int := 3; let n' : Int := 1; let x' : Int := 1; let b : Int := 1; let h : Int := 5; let c : Int := 1
    let M : Int := 0; let t : Int := 1; let A : Int := -3; let R : Int := 2; let L := -(h * n' * t) + m * A
    x' * b + h = m * R ∧ L % 2 = (1 + t) % 2 ∧
      (M * L + m * t + n' * x' * ((m * n') * c * t * t - b * M * t + (m * n') * M * M)) % (2 * m) = 0 ∧
      (M * L + n' * x' * ((m * n') * c * t * t - b * M * t + (m * n') * M * M)) % (2 * m) = 3 := by decide

/-! ## The Legendre symbol mod `d`, by Euler's criterion -/

/-- `(a/d)` by Euler's criterion -/
def leg (d : Nat) (a : Int) : Int :=
  let r := (a % (d : Int)).toNat
  if r = 0 then 0 else if r ^ ((d - 1) / 2) % d = 1 then 1 else -1

/-- `(ab/d) = (a/d)(b/d)` at every pair of residues -/
def mulOK (d : Nat) : Bool :=
  (List.range d).all fun a => (List.range d).all fun b => leg d ((a : Int) * b) == leg d a * leg d b

theorem mul_11 : mulOK 11 = true := by decide +kernel
theorem mul_19 : mulOK 19 = true := by decide +kernel
theorem mul_43 : mulOK 43 = true := by decide +kernel
theorem mul_67 : mulOK 67 = true := by decide +kernel
theorem mul_163 : mulOK 163 = true := by decide +kernel

/-- `(4/d) = 1` -/
theorem four_11_163 : leg 11 4 = 1 ∧ leg 19 4 = 1 ∧ leg 43 4 = 1 ∧ leg 67 4 = 1 ∧ leg 163 4 = 1 := by decide

theorem leg_congr {d : Nat} {a b : Int} (h : a % (d : Int) = b % (d : Int)) : leg d a = leg d b := by
  unfold leg; rw [h]

theorem leg_emod {d : Nat} (a : Int) : leg d (a % (d : Int)) = leg d a :=
  leg_congr (Int.emod_emod_of_dvd a (Int.dvd_refl _))

/-- **Complete multiplicativity**, from the table at the residues. -/
theorem leg_mul {d : Nat} (hd : 0 < d) (hm : mulOK d = true) (a b : Int) : leg d (a * b) = leg d a * leg d b := by
  have hd' : (0 : Int) < d := by omega
  have ha0 : 0 ≤ a % (d : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (d : Int) := Int.emod_nonneg b (by omega)
  have ha1 : a % (d : Int) < d := Int.emod_lt_of_pos a hd'
  have hb1 : b % (d : Int) < d := Int.emod_lt_of_pos b hd'
  have hA : ((a % (d : Int)).toNat : Int) = a % (d : Int) := Int.toNat_of_nonneg ha0
  have hB : ((b % (d : Int)).toNat : Int) = b % (d : Int) := Int.toNat_of_nonneg hb0
  unfold mulOK at hm
  rw [List.all_eq_true] at hm
  have h1 := hm (a % (d : Int)).toNat (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (b % (d : Int)).toNat (List.mem_range.mpr (by omega))
  rw [hA, hB, beq_iff_eq, leg_emod, leg_emod] at h2
  rw [← h2]
  exact leg_congr (Int.mul_emod a b d)

/-- **The weight.** At `d ∣ x` and `(m/d) = 1`, `(2(2mj + kn'x)/d) = (j/d)`. -/
theorem line_weight {d : Nat} (hd : 0 < d) (hmul : mulOK d = true) (h4 : leg d 4 = 1) {m n' j k x : Int}
    (hm : leg d m = 1) (hx : x % (d : Int) = 0) : leg d (2 * (2 * m * j + k * n' * x)) = leg d j := by
  obtain ⟨X, rfl⟩ := Int.dvd_of_emod_eq_zero hx
  have e : (2 * (2 * m * j + k * n' * (d * X))) % (d : Int) = (4 * m * j) % (d : Int) := by
    have : 2 * (2 * m * j + k * n' * (d * X)) = 4 * m * j + d * (2 * k * n' * X) := by grind
    rw [this, Int.add_mul_emod_self_left]
  rw [leg_congr e, leg_mul hd hmul, leg_mul hd hmul, h4, hm]; omega

/-! ## The Gauss sum of `χ_{-d}` in `ℤ[X]/(X^d - 1)` -/

/-- the coefficient of `X^s` in `g²`, `g = Σ_r (r/d) X^r` -/
def gsq (d s : Nat) : Int :=
  (List.range d).foldl (fun (acc : Int) (r : Nat) => acc + leg d (r : Int) * leg d ((s + d - r : Nat) : Int)) 0

/-- `g² = -d + Σ_s X^s` -/
def gaussSqOK (d : Nat) : Bool := (List.range d).all fun s => gsq d s == if s = 0 then 1 - (d : Int) else 1

/-- **`g² = -d + Σ_s X^s`**, so `g² = -d` at a primitive `d`th root of unity. -/
theorem gauss_sq : gaussSqOK 11 = true ∧ gaussSqOK 19 = true ∧ gaussSqOK 43 = true ∧ gaussSqOK 67 = true ∧
    gaussSqOK 163 = true := by decide +kernel

/-- `Σ_{r mod d} (r/d) = 0`: Hecke's correction, the same at every class, cancels. -/
def chiSum (d : Nat) : Int := (List.range d).foldl (fun (acc : Int) (r : Nat) => acc + leg d (r : Int)) 0

theorem chi_sum : chiSum 11 = 0 ∧ chiSum 19 = 0 ∧ chiSum 43 = 0 ∧ chiSum 67 = 0 ∧ chiSum 163 = 0 := by
  decide +kernel

/-! ## The expansion, coefficient by coefficient -/

/-- the number of `γ = (a + c√-d)/2 ∈ O_K` with `Nγ = N`, for `a < 36`, `c < cmax` -/
def reps (d cmax N : Nat) : Int :=
  ((List.range 36).flatMap fun a => (List.range cmax).map fun c => (a, c)).foldl
    (fun acc ac => if (ac.1 + ac.2) % 2 = 0 ∧ ac.1 * ac.1 + d * ac.2 * ac.2 = 4 * N then
      acc + (if ac.1 = 0 then 1 else 2) * (if ac.2 = 0 then 1 else 2) else acc) 0

/-- `2 Σ_{δ ∣ N} (δ/d)` -/
def divSum (d N : Nat) : Int :=
  2 * ((List.range (N + 1)).filter fun δ => δ ≠ 0 ∧ N % δ = 0).foldl
    (fun (acc : Int) (δ : Nat) => acc + leg d (δ : Int)) 0

/-- every `1 ≤ N ≤ top`; `cmax` with `d·cmax² > 4·top` covers every `c` -/
def checkExpansion (d cmax top : Nat) : Bool :=
  d * cmax * cmax > 4 * top && (List.range top).all fun i => reps d cmax (i + 1) == divSum d (i + 1)

/-- **The expansion.** `Σ_j (j/d)/(j + w) = (2π/√d) Σ_{ν ≥ 1} (ν/d) e(νw/d)` by Lipschitz and the Gauss sum, the
`k = 0` term is `2L(1, χ_{-d}) = 2π/√d`, and `±k` agree; so `Σ (j/d)/(j + kz) = (2π/√d) Θ(z/d)` as the coefficients
agree, for `N ≤ 300`. -/
theorem expansion_coeffs : checkExpansion 11 11 300 = true ∧ checkExpansion 19 8 300 = true ∧
    checkExpansion 43 6 300 = true ∧ checkExpansion 67 5 300 = true ∧ checkExpansion 163 3 300 = true := by
  decide +kernel

/-! ## The constants, as exponents of 2 in halves and of `d` in quarters -/

/-- Poisson over `L` in a class mod `2m`: `(1/(2m)) √(8n²/(2√d)) = n/(m d^{1/4})`, exponents `(3 - 1 - 2, -1)`.
`E(𝔟) = (2π/(√d m)) conj Θ(z/d)` gives `T_u = d^{1/4} (n/(2π)) E(𝔟)`: the exponent of `d` is `-1 + 2`. Then
`L = ½ Σ φ(u) E = ½ (2π/(d^{1/4} n)) |ϑ_φ|²`: exponents `(-2 + 2, -1)`, those of `π/(d^{1/4} n)`. -/
theorem exponent_line : ((3 : Int) - 1 - 2, (-1 : Int)) = (0, -1) ∧ (-1 : Int) + 2 = 1 ∧
    ((-2 : Int) + 2, (-1 : Int)) = (0, -1) := by decide

end ThetaLaws.Inert2
