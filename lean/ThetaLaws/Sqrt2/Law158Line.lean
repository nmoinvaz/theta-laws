import ThetaLaws.Sqrt2.Law157

/-!
# Law (158): the `L` line

`proofs/sqrt-2-lines.md`. For `u ∈ (ℤ/n)*` the line has `m = ∏_{p ∤ u - 1} p`, `n' = n/m`, `x ≡ 0 (mod 8)` with
`x ≡ b(1 + u)/(1 - u) (mod m)`, `𝔟 = mℤ + n'(x + √-2)ℤ` and `z = n'(x + √-2)/m`, so `β = mj + kn'(x + √-2)`.

* `line_norm`, `line_phase`: with `N(q) = n = mn'`, `q̄ γ₀ = b + √-2` and `N(γ₀) = nc`, `γ = Mq + tγ₀` has
  `N(γ) = nM² + 2bMt + nct²`, and `8m ∣ 4hn'Mt + xn'N(γ) - 4mMt` when `xb + 2h ≡ 0 (mod m)`, `8 ∣ x` and `h` odd.
  So the phase `e(hn'Mt/(2m))` of the Poisson step is `e(-xn'N(γ)/(8m)) (-1)^{Mt}`.
* `line_classes`: `γ₀ ≡ b + (1 + bq₂)√-2 (mod 2)` and `q ≡ 1 + q₂√-2`, so `γ ∈ 2ℤ[√-2]` exactly at `M, t` even,
  and at `b` odd `γ ≡ √-2 (mod 2)` exactly at `M, t` odd.
* `line_weight`: `β ≡ mj (mod 8)` in its real part, and `χ₋₈(mj) = χ₋₈(j)` at `m ≡ 1, 3 (mod 8)`.
* `expansion_lines`: with `s₁(k) = 1 - 2[k ≡ 2 (mod 4)]` and `s₂(k) = -1 + 2[4 ∣ k]`, the coefficients of
  `Σ χ₋₈(j) s(k)/(j + kz)` are those of `Θ(z/8) - 2Θ(z/4) + 2Θ(z/2)` and `2Θ(z/2) - Θ(z/8)`, counted against the
  points of `a² + 2c² = N` for `N ≤ 300`.

Hecke's limit and expansion, Poisson summation, the cancellation of the `β` and `(k, l)` that share a prime with
`n`, Dirichlet's `r(N) = 2 Σ_{d ∣ N} χ₋₈(d)` past 300, the period and the formula of Birch and Swinnerton-Dyer stay
hypotheses.
-/

namespace ThetaLaws.Sqrt2

/-- the norm of `ℤ[√-2]` -/
def nrm (x : Z2) : Int := x.re * x.re + 2 * x.im * x.im

/-- `Mq + tg` -/
def comb (M t : Int) (q g : Z2) : Z2 := ⟨M * q.re + t * g.re, M * q.im + t * g.im⟩

/-- **The norm of `γ = Mq + tγ₀`.** With `N(q) = n`, `q̄ γ₀ = b + √-2` and `N(γ₀) = nc`. -/
theorem line_norm {q g : Z2} {n b c M t : Int} (hq : nrm q = n) (hqg : Z2.conj q * g = ⟨b, 1⟩)
    (hg : nrm g = n * c) : nrm (comb M t q g) = n * M * M + 2 * b * M * t + n * c * t * t := by
  have hre := congrArg Z2.re hqg
  simp only [Z2.conj, Z2.mul_re] at hre
  simp only [nrm] at hq hg
  simp only [nrm, comb]
  have e : (M * q.re + t * g.re) * (M * q.re + t * g.re) + 2 * (M * q.im + t * g.im) * (M * q.im + t * g.im) =
      M * M * (q.re * q.re + 2 * q.im * q.im) + 2 * M * t * (q.re * g.re - 2 * -q.im * g.im) +
      t * t * (g.re * g.re + 2 * g.im * g.im) := by grind
  rw [e, hq, hre, hg]; grind

/-- **The phase of the Poisson step.** Let `n = mn'` with `m`, `n'` odd, `8 ∣ x`, `h` odd and `xb + 2h = mR`.
Then `8m ∣ 4hn'Mt + xn'(nM² + 2bMt + nct²) - 4mMt`: `e(hn'Mt/(2m)) = e(-xn'N(γ)/(8m)) (-1)^{Mt}`. -/
theorem line_phase {m n' x b h c M t R : Int} (hm : m % 2 = 1) (hn' : n' % 2 = 1) (hx : x % 8 = 0)
    (hh : h % 2 = 1) (hR : x * b + 2 * h = m * R) :
    (4 * h * n' * M * t + x * n' * (m * n' * M * M + 2 * b * M * t + m * n' * c * t * t) - 4 * m * M * t) %
      (8 * m) = 0 := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 8 * X := ⟨x / 8, by omega⟩
  -- `Rm ≡ 2h (mod 8)` with `m` odd, so `R ≡ 2 (mod 4)` and `n'R - 2 ≡ 0 (mod 4)`
  have hR4 : R % 4 = 2 := by
    have h8 : (8 * X * b + 2 * h) % 8 = (m * R) % 8 := by rw [hR]
    have e1 : (8 * X * b + 2 * h) % 8 = (2 * h) % 8 := by rw [Int.mul_assoc]; omega
    rw [e1] at h8
    have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
    have hR8 : R % 8 = 0 ∨ R % 8 = 1 ∨ R % 8 = 2 ∨ R % 8 = 3 ∨ R % 8 = 4 ∨ R % 8 = 5 ∨ R % 8 = 6 ∨
        R % 8 = 7 := by omega
    have hmR := Int.mul_emod m R 8
    rcases hm8 with hm8 | hm8 | hm8 | hm8 <;> rcases hR8 with hR8 | hR8 | hR8 | hR8 | hR8 | hR8 | hR8 | hR8 <;>
      rw [hm8, hR8] at hmR <;> omega
  obtain ⟨K, hK⟩ : ∃ K, n' * R - 2 = 4 * K := by
    have h4 := Int.mul_emod n' R 4
    rw [hR4] at h4
    have : n' % 4 = 1 ∨ n' % 4 = 3 := by omega
    rcases this with h | h <;> rw [h] at h4 <;> exact ⟨(n' * R - 2) / 4, by omega⟩
  have e : 4 * h * n' * M * t + 8 * X * n' * (m * n' * M * M + 2 * b * M * t + m * n' * c * t * t) -
      4 * m * M * t = 2 * n' * M * t * (8 * X * b + 2 * h) - 4 * m * M * t +
      8 * m * (X * n' * n' * M * M + X * n' * n' * c * t * t) := by grind
  rw [e, hR]
  have e2 : 2 * n' * M * t * (m * R) - 4 * m * M * t + 8 * m * (X * n' * n' * M * M + X * n' * n' * c * t * t) =
      8 * m * (M * t * K + X * n' * n' * M * M + X * n' * n' * c * t * t) := by
    have : 2 * n' * M * t * (m * R) - 4 * m * M * t = 2 * m * M * t * (n' * R - 2) := by grind
    rw [this, hK]; grind
  rw [e2]; exact Int.mul_emod_right _ _

/-- `γ mod 2` from `M, t mod 2`, with `q ≡ 1 + q₂√-2` and `γ₀ ≡ b + (1 + bq₂)√-2` -/
def cls (M t q2 b : Fin 2) : Fin 2 × Fin 2 := (M + t * b, M * q2 + t * (1 + b * q2))

/-- **The classes mod 2.** `γ ≡ 0` exactly at `M, t` even; at `b` odd, `γ ≡ √-2` exactly at `M, t` odd. -/
theorem line_classes : ∀ M t q2 b : Fin 2, (cls M t q2 b = (0, 0) ↔ M = 0 ∧ t = 0) ∧
    (b = 1 → (cls M t q2 b = (0, 1) ↔ M = 1 ∧ t = 1)) := by decide

/-- `γ₀ = (b + √-2) q/n` with `n` odd: `γ₀ ≡ b + (1 + bq₂)√-2 (mod 2)` -/
theorem gamma0_mod2 {q g : Z2} {n b : Int} (hn : n % 2 = 1) (hq : q.re % 2 = 1)
    (hg : (⟨n * g.re, n * g.im⟩ : Z2) = (⟨b, 1⟩ : Z2) * q) :
    g.re % 2 = b % 2 ∧ g.im % 2 = (1 + b * q.im) % 2 := by
  have hre := congrArg Z2.re hg
  have him := congrArg Z2.im hg
  simp only [Z2.mul_re, Z2.mul_im] at hre him
  have p1 := Int.mul_emod n g.re 2
  have p2 := Int.mul_emod n g.im 2
  have p3 := Int.mul_emod b q.re 2
  rw [hn, Int.one_mul, Int.emod_emod_of_dvd _ (by decide)] at p1 p2
  rw [hq, Int.mul_one] at p3
  constructor <;> omega

/-- `χ₋₈` at odd `a` -/
def chi8mOdd (a : Int) : Int := if a % 8 = 1 ∨ a % 8 = 3 then 1 else -1

/-- **The weight.** `a = mj + kn'x ≡ mj (mod 8)`, and `χ₋₈(mj) = χ₋₈(j)` at `m ≡ 1, 3 (mod 8)`. -/
theorem line_weight {m n' j k x : Int} (hm : m % 8 = 1 ∨ m % 8 = 3) (hj : j % 2 = 1) (hx : x % 8 = 0) :
    chi8mOdd (m * j + k * n' * x) = chi8mOdd j := by
  have e : (m * j + k * n' * x) % 8 = (m * j) % 8 := by
    obtain ⟨X, rfl⟩ : ∃ X, x = 8 * X := ⟨x / 8, by omega⟩
    have : m * j + k * n' * (8 * X) = m * j + 8 * (k * n' * X) := by grind
    rw [this]; omega
  have hmj := Int.mul_emod m j 8
  have hj8 : j % 8 = 1 ∨ j % 8 = 3 ∨ j % 8 = 5 ∨ j % 8 = 7 := by omega
  unfold chi8mOdd
  rw [e]
  rcases hm with hm | hm <;> rcases hj8 with hj8 | hj8 | hj8 | hj8 <;> rw [hm, hj8] at hmj <;>
    split <;> split <;> omega

/-! ## The expansion, coefficient by coefficient -/

/-- `χ₋₈` on `ℕ` -/
def chiN (d : Nat) : Int := if d % 8 = 1 ∨ d % 8 = 3 then 1 else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0

/-- the weight of `k` at the first line, `(-1)^k (-1)^{[4 ∤ k]}` -/
def s1 (k : Nat) : Int := if k % 4 = 2 then -1 else 1

/-- the weight of `k` at the second line, `(-1)^{[4 ∤ k]}` -/
def s2 (k : Nat) : Int := if k % 4 = 0 then 1 else -1

/-- `Σ_{kν = N} s(k) χ₋₈(ν)` -/
def conv (s : Nat → Int) (N : Nat) : Int :=
  ((List.range (N + 1)).filter fun d => d ≠ 0 ∧ N % d = 0).foldl (fun acc d => acc + chiN d * s (N / d)) 0

/-- the number of `(a, c) ∈ ℤ²` with `a² + 2c² = N`, for `N < 324` -/
def reps (N : Nat) : Int :=
  ((List.range 18).flatMap fun a => (List.range 13).map fun c => (a, c)).foldl
    (fun acc ac => if ac.1 * ac.1 + 2 * ac.2 * ac.2 = N then
      acc + (if ac.1 = 0 then 1 else 2) * (if ac.2 = 0 then 1 else 2) else acc) 0

/-- `r(N/d)`, 0 unless `d ∣ N` -/
def repsDiv (N d : Nat) : Int := if N % d = 0 then reps (N / d) else 0

/-- both lines at every `1 ≤ N ≤ top`, for `top < 324` -/
def checkLines (top : Nat) : Bool :=
  (List.range top).all fun i =>
    let N := i + 1
    2 * conv s1 N == reps N - 2 * repsDiv N 2 + 2 * repsDiv N 4 &&
    2 * conv s2 N == 2 * repsDiv N 4 - reps N

/-- **The expansions.** `Σ χ₋₈(j) s(k)/(j + kz) = (π/√2)(1 + 2 Σ_N conv(N) e(Nz/8))` by Lipschitz and the Gauss sum
of `χ₋₈`; `2 conv(N)` is the coefficient of `e(Nz/8)` in `G`, for `N ≤ 300`. -/
theorem expansion_lines : checkLines 300 = true := by decide +kernel

/-- the weights split into indicators: `s₁ = 1 - 2[2 ∣ k] + 2[4 ∣ k]` and `s₂ = -1 + 2[4 ∣ k]` -/
theorem weights_split : ∀ k : Fin 4,
    s1 k.val = 1 - 2 * (if k.val % 2 = 0 then 1 else 0) + 2 * (if k.val % 4 = 0 then 1 else 0) ∧
    s2 k.val = -1 + 2 * (if k.val % 4 = 0 then 1 else 0) := by decide

theorem s_periodic (k : Nat) : s1 k = s1 (k % 4) ∧ s2 k = s2 (k % 4) := by
  simp [s1, s2]

/-! ## The sign of `T''_u` -/

/-- `(-1)^t` from `(-4/k)(-4/l)` and `(-1)^M` from the shift by `m` give `(-1)^{Mt + M + t}`, which is `+1`
exactly at `M, t` even -/
theorem tpp_sign : ∀ M t : Fin 2, (M * t + M + t = 0 ↔ M = 0 ∧ t = 0) := by decide

end ThetaLaws.Sqrt2
