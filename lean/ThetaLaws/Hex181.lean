import ThetaLaws.Composite19

/-!
# Law (181): the line of `y² = x³ - 1` over `ℚ(√-3)`

Core Lean only, no Mathlib. `proofs/composite-19.md`, "## Law (181)". The lines are those of (19) at composite
`n`: `β = mj + kn'(x + ω)` with `m ≡ n' ≡ 1 (mod 6)` and `x ≡ 2 (mod 3)`, and `E(𝔟)` weighs the primary `β` by
`(-4/Nβ)`. With `S(v) = Σ_{a, c} (-1)^{a+c} e((a² + 3c²)v)`, the claim per line is
`(2√3m/π) E(𝔟) = conj S(z/3) = √(2√3) (m/(√2 n)) T_u` with `T_u` the Poisson sum at `τ/2`.

* `primary`, `norm_mod4`, `weight_k`: `β` is primary exactly at `k` even and `j ≡ 1 (mod 6)`, and there
  `(-4/Nβ) = (-1)^{k/2}`, as `Nβ ≡ 1 - B (mod 4)` with `B = kn'`.
* `psi_table`, `hecke_column`, `coefficients`: Lipschitz's terms carry `sin(πr/3) = (√3/2)(-1)^{r+1}χ₋₃(r)`,
  Hecke's column sum vanishes, and `2 Σ_{rk = N} (-1)^{r+k+1} χ₋₃(r) = Σ_{a² + 3c² = N} (-1)^{a+c}` for
  `N ≤ 300`.
* `norm_gamma`, `c_odd`: `N(t(r + ω) - Mn) = n(nct² - bMt + nM²)` with `b = 2r - 1` and `r² - r + 1 = n²c`, and
  `c` is odd.
* `phase`: with `s = -hn't + mK ≡ t (mod 2)` and `3h - (1 - 2x)b = mH`, `6m` divides
  `3Ms + (2x - 1)n' N(γ) - 3m(t + M)`, so the phase of the Poisson step is `(-1)^{t+M}` times that of
  `conj e(N(γ) z/3)`.
* `class_zero`, `class_inj`, `norm_odd`: `(t, M) ≡ (0, 0) (mod 2)` gives `γ' ∈ 2O_K`, and the other three
  classes give the three odd classes mod 2, each of odd norm. Each odd class sums to `A(v)`, so the signs
  `(-1)^{t+M}` give `Θ(4v) + A(v) - 2A(v) = S(v)`.
* `models`: the hypotheses of `phase` at every line of `n = 7`, 13, 19 and 91, by decide.

Hecke's limit, Lipschitz's formula, Poisson summation, and the classical count of `a² + 3c² = N` that gives
`coefficients` at every `N`, stay hypotheses.
-/

namespace ThetaLaws.Hex181

/-- **Primary elements.** `β = (mj + kn'x) + kn'ω` has `a` odd, `b` even and `a + b ≡ 1 (mod 3)` exactly when
`k` is even and `j ≡ 1 (mod 6)`. -/
theorem primary {m n1 x j k : Int} (hm : m % 6 = 1) (hn : n1 % 6 = 1) (hx : x % 3 = 2) :
    ((m * j + k * n1 * x) % 2 = 1 ∧ (k * n1) % 2 = 0 ∧ (m * j + k * n1 * x + k * n1) % 3 = 1) ↔
      (k % 2 = 0 ∧ j % 6 = 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 6 * M + 1 := ⟨m / 6, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n1 = 6 * N + 1 := ⟨n1 / 6, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, x = 3 * X + 2 := ⟨x / 3, by omega⟩
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
  · obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
    have e1 : (6 * M + 1) * j + 2 * k' * (6 * N + 1) * (3 * X + 2) =
        j + 2 * (3 * M * j + 18 * k' * N * X + 12 * k' * N + 3 * k' * X + 2 * k') := by grind
    have e2 : 2 * k' * (6 * N + 1) = 2 * (6 * k' * N + k') := by grind
    have e3 : (6 * M + 1) * j + 2 * k' * (6 * N + 1) * (3 * X + 2) + 2 * k' * (6 * N + 1) =
        j + 3 * (2 * M * j + 12 * k' * N * X + 12 * k' * N + 2 * k' * X + 2 * k') := by grind
    rw [e3, e1, e2]
    omega
  · obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' + 1 := ⟨k / 2, by omega⟩
    have e2 : (2 * k' + 1) * (6 * N + 1) = 2 * (6 * k' * N + k' + 3 * N) + 1 := by grind
    rw [e2]
    omega

/-- `N(A + Bω) ≡ 1 - B (mod 4)` at `A` odd and `B` even. -/
theorem norm_mod4 {A B : Int} (hA : A % 2 = 1) (hB : B % 2 = 0) : (A * A - A * B + B * B) % 4 = (1 - B) % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a + 1 := ⟨A / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, B = 2 * c := ⟨B / 2, by omega⟩
  have e : (2 * a + 1) * (2 * a + 1) - (2 * a + 1) * (2 * c) + 2 * c * (2 * c) =
      4 * (a * a + a - a * c + c * c) + (1 - 2 * c) := by grind
  rw [e]
  omega

/-- With `k` even and `n'` odd, `B = kn' ≡ 0 (mod 4)` exactly at `4 ∣ k`: the weight is `(-1)^{k/2}`. -/
theorem weight_k {k n1 : Int} (hk : k % 2 = 0) (hn : n1 % 2 = 1) : (k * n1) % 4 = 0 ↔ k % 4 = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n1 = 2 * n' + 1 := ⟨n1 / 2, by omega⟩
  have e : 2 * k' * (2 * n' + 1) = 4 * (k' * n') + 2 * k' := by grind
  rw [e]
  omega

/-! ## The expansion -/

/-- `χ₋₃` -/
def chi3 (r : Int) : Int := if r % 3 = 1 then 1 else if r % 3 = 2 then -1 else 0

/-- **Lipschitz's sine.** `2 sin(πr/3)/√3` is `0, 1, 1, 0, -1, -1` at `r ≡ 0, …, 5 (mod 6)`, which is
`(-1)^{r+1} χ₋₃(r)`. -/
theorem psi_table : [0, 1, 2, 3, 4, 5].map (fun r : Int => (if r % 2 = 0 then -1 else 1) * chi3 r) =
    [0, 1, 1, 0, -1, -1] := by decide

/-- **Hecke's column.** At period 12 in `k`, the column sums are `(-1)^{k/2}` at even `k` and 0 at odd `k`, and
Hecke's correction `Σ_{k=1}^{11} (1 - k/6) (-1)^{k/2}` over even `k` is `Σ_{κ=1}^{5} (3 - κ)(-1)^κ / 3 = 0`. So the
constant term is that of the column `k = 0`, `(π/6) cot(π/6) = π/(2√3)`. -/
theorem hecke_column : ([1, 2, 3, 4, 5].map (fun a : Int => (3 - a) * (if a % 2 = 0 then 1 else -1))).foldl (· + ·) 0
    = 0 := by decide

/-- `2 Σ_{rk = N} (-1)^{r+k+1} χ₋₃(r)` -/
def lhs (N : Nat) : Int :=
  2 * ((List.range (N + 1)).foldl (fun acc r =>
    if r ≠ 0 ∧ N % r = 0 then acc + (if (r + N / r) % 2 = 0 then -1 else 1) * chi3 r else acc) 0)

/-- `Σ_{a² + 3c² = N} (-1)^{a+c}`, over `a, c ≥ 0` with multiplicity 2 at nonzero values -/
def rhs (N : Nat) : Int :=
  (List.range 18).foldl (fun acc a => (List.range 11).foldl (fun acc c =>
    if a * a + 3 * c * c = N then
      acc + (if a = 0 then 1 else 2) * (if c = 0 then 1 else 2) * (if (a + c) % 2 = 0 then 1 else -1)
    else acc) acc) 0

/-- **Coefficients.** `2 Σ_{rk = N} (-1)^{r+k+1} χ₋₃(r) = Σ_{a² + 3c² = N} (-1)^{a+c}` for `1 ≤ N ≤ 300`, the
expansion `(2√3m/π) E(𝔟) = conj S(z/3)` with constant term 1. -/
theorem coefficients : (List.range 300).all (fun N => lhs (N + 1) == rhs (N + 1)) = true := by decide +kernel

/-! ## The Poisson step -/

/-- **Norm.** With `r² - r + 1 = n²c`, `N(t(r + ω) - Mn) = n(nct² - (2r - 1)Mt + nM²)`. -/
theorem norm_gamma {t M n r c : Int} (hr : r * r - r + 1 = n * n * c) :
    ZW.norm ⟨t * r - M * n, t⟩ = n * (n * c * t * t - (2 * r - 1) * M * t + n * M * M) := by
  unfold ZW.norm
  dsimp only
  have E : r * r - r + 1 - n * n * c = 0 := by omega
  have key : (t * r - M * n) * (t * r - M * n) - (t * r - M * n) * t + t * t -
      n * (n * c * t * t - (2 * r - 1) * M * t + n * M * M) = t * t * (r * r - r + 1 - n * n * c) := by grind
  rw [E] at key
  omega

/-- `c` is odd: `r² - r + 1` is odd. -/
theorem c_odd {r n c : Int} (hr : r * r - r + 1 = n * n * c) : c % 2 = 1 := by
  have hl : (r * r - r + 1) % 2 = 1 := by
    rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h | h
    · obtain ⟨r', rfl⟩ : ∃ r', r = 2 * r' := ⟨r / 2, by omega⟩
      have e : 2 * r' * (2 * r') - 2 * r' + 1 = 2 * (2 * r' * r' - r') + 1 := by grind
      rw [e]; omega
    · obtain ⟨r', rfl⟩ : ∃ r', r = 2 * r' + 1 := ⟨r / 2, by omega⟩
      have e : (2 * r' + 1) * (2 * r' + 1) - (2 * r' + 1) + 1 = 2 * (2 * r' * r' + r') + 1 := by grind
      rw [e]; omega
  rw [hr] at hl
  rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with h | h
  · obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    have e : n * n * (2 * c') = 2 * (n * n * c') := by grind
    rw [e] at hl; omega
  · exact h

/-- `K` is even when `s = -hn't + mK ≡ t (mod 2)` with `m, n', h` odd. -/
theorem k_even {m n1 h t K s : Int} (hm : m % 2 = 1) (hn : n1 % 2 = 1) (hh : h % 2 = 1)
    (hs : s = -h * n1 * t + m * K) (hst : s % 2 = t % 2) : K % 2 = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n1 = 2 * c + 1 := ⟨n1 / 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, h = 2 * d + 1 := ⟨h / 2, by omega⟩
  subst hs
  have e : -(2 * d + 1) * (2 * c + 1) * t + (2 * a + 1) * K = 2 * (-(2 * d * c + d + c) * t + a * K) - t + K := by
    grind
  rw [e] at hst
  omega

/-- `6 ∣ H` when `mH = 6Y` with `m` prime to 6. -/
theorem six_dvd {m H Y : Int} (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (h : m * H = 6 * Y) : H % 6 = 0 := by
  have h2 : H % 2 = 0 := by
    obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    have e : (2 * a + 1) * H = 2 * (a * H) + H := by grind
    rw [e] at h
    omega
  have h3 : H % 3 = 0 := by
    rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h1 | h1
    · obtain ⟨a, rfl⟩ : ∃ a, m = 3 * a + 1 := ⟨m / 3, by omega⟩
      have e : (3 * a + 1) * H = 3 * (a * H) + H := by grind
      rw [e] at h
      omega
    · obtain ⟨a, rfl⟩ : ∃ a, m = 3 * a + 2 := ⟨m / 3, by omega⟩
      have e : (3 * a + 2) * H = 3 * (a * H) + 2 * H := by grind
      rw [e] at h
      omega
  omega

/-- `t² - t` is even. -/
theorem sq_sub_self (t : Int) : ∃ Q, t * t - t = 2 * Q := by
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h
  · obtain ⟨t', rfl⟩ : ∃ t', t = 2 * t' := ⟨t / 2, by omega⟩
    exact ⟨2 * t' * t' - t', by grind⟩
  · obtain ⟨t', rfl⟩ : ∃ t', t = 2 * t' + 1 := ⟨t / 2, by omega⟩
    exact ⟨2 * t' * t' + t', by grind⟩

/-- **The phase.** With `n = mn'`, `s = -hn't + mK ≡ t (mod 2)`, `3h - (1 - 2x)b = mH`, `x ≡ 2 (mod 3)`, `m` prime
to 6 and `n', h, b, c` odd, `6m` divides `3Ms + (2x - 1)n' N(γ) - 3m(t + M)` for
`N(γ) = nct² - bMt + nM²`. -/
theorem phase {m n1 h b x c M t s K H : Int} (hs : s = -h * n1 * t + m * K) (hH : 3 * h - (1 - 2 * x) * b = m * H)
    (hx : x % 3 = 2) (hm3 : m % 3 ≠ 0) (hm : m % 2 = 1) (hn : n1 % 2 = 1) (hh : h % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 1) (hst : s % 2 = t % 2) :
    (3 * M * s + (2 * x - 1) * n1 * ((m * n1) * c * t * t - b * M * t + (m * n1) * M * M) - 3 * m * (t + M)) %
      (6 * m) = 0 := by
  have hK := k_even hm hn hh hs hst
  obtain ⟨K2, rfl⟩ : ∃ K2, K = 2 * K2 := ⟨K / 2, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, x = 3 * X + 2 := ⟨x / 3, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, h = 2 * d + 1 := ⟨h / 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, b = 2 * e + 1 := ⟨b / 2, by omega⟩
  have hY : 3 * (2 * d + 1) - (1 - 2 * (3 * X + 2)) * (2 * e + 1) = 6 * (d + 2 * X * e + X + e + 1) := by grind
  have hH6 := six_dvd hm hm3 (show m * H = 6 * (d + 2 * X * e + X + e + 1) by omega)
  obtain ⟨H6, rfl⟩ : ∃ H6, H = 6 * H6 := ⟨H / 6, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n1 = 2 * N + 1 := ⟨n1 / 2, by omega⟩
  obtain ⟨c2, rfl⟩ : ∃ c2, c = 2 * c2 + 1 := ⟨c / 2, by omega⟩
  obtain ⟨P, hP⟩ := sq_sub_self M
  obtain ⟨Q, hQ⟩ := sq_sub_self t
  subst hs
  have E1 : 3 * (2 * d + 1) - (1 - 2 * (3 * X + 2)) * (2 * e + 1) - m * (6 * H6) = 0 := by omega
  have E2 : t * t - t - 2 * Q = 0 := by omega
  have E3 : M * M - M - 2 * P = 0 := by omega
  have key : 3 * M * (-(2 * d + 1) * (2 * N + 1) * t + m * (2 * K2)) +
      (2 * (3 * X + 2) - 1) * (2 * N + 1) * ((m * (2 * N + 1)) * (2 * c2 + 1) * t * t - (2 * e + 1) * M * t +
        (m * (2 * N + 1)) * M * M) - 3 * m * (t + M) -
      6 * m * (M * K2 - H6 * M * (2 * N + 1) * t +
        2 * (2 * X + 1) * (N * N + N) * ((2 * c2 + 1) * t * t + M * M) + (2 * X + 1) * c2 * t * t +
        X * (t * t + M * M) + Q + P) =
      -M * (2 * N + 1) * t * (3 * (2 * d + 1) - (1 - 2 * (3 * X + 2)) * (2 * e + 1) - m * (6 * H6)) +
      3 * m * ((t * t - t - 2 * Q) + (M * M - M - 2 * P)) := by grind
  rw [E1, E2, E3] at key
  simp only [Int.mul_zero, Int.add_zero] at key
  exact Int.emod_eq_zero_of_dvd ⟨M * K2 - H6 * M * (2 * N + 1) * t +
    2 * (2 * X + 1) * (N * N + N) * ((2 * c2 + 1) * t * t + M * M) + (2 * X + 1) * c2 * t * t +
    X * (t * t + M * M) + Q + P, by omega⟩

/-- **Classes.** With `n` odd, `γ' = t(r + ω) - Mn` is `≡ 0 (mod 2)` exactly when `t` and `M` are even. -/
theorem class_zero {t M r n : Int} (hn : n % 2 = 1) :
    ((t * r - M * n) % 2 = 0 ∧ t % 2 = 0) ↔ (t % 2 = 0 ∧ M % 2 = 0) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht | ht
  · obtain ⟨a, rfl⟩ : ∃ a, t = 2 * a := ⟨t / 2, by omega⟩
    have e : 2 * a * r - M * (2 * c + 1) = 2 * (a * r - M * c) - M := by grind
    rw [e]
    omega
  · omega

/-- **Classes.** With `n` odd, `(t, M) ↦ γ' (mod 2)` is injective on `(t, M) (mod 2)`. -/
theorem class_inj {t M t' M' r n : Int} (hn : n % 2 = 1) (ht : t % 2 = t' % 2)
    (hg : (t * r - M * n) % 2 = (t' * r - M' * n) % 2) : M % 2 = M' % 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, t' = t + 2 * a := ⟨(t' - t) / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
  have e1 : (t + 2 * a) * r - M' * (2 * c + 1) = t * r + 2 * (a * r - M' * c) - M' := by grind
  have e2 : t * r - M * (2 * c + 1) = t * r - 2 * (M * c) - M := by grind
  rw [e1, e2] at hg
  omega

/-- **Classes.** `N(A + Bω)` is odd exactly when `A + Bω ≢ 0 (mod 2)`. -/
theorem norm_odd (A B : Int) : (A * A - A * B + B * B) % 2 = 1 ↔ ¬(A % 2 = 0 ∧ B % 2 = 0) := by
  rcases (by omega : A % 2 = 0 ∨ A % 2 = 1) with hA | hA <;>
    rcases (by omega : B % 2 = 0 ∨ B % 2 = 1) with hB | hB
  · obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by omega⟩
    have e : 2 * a * (2 * a) - 2 * a * (2 * b) + 2 * b * (2 * b) = 2 * (2 * a * a - 2 * a * b + 2 * b * b) := by
      grind
    rw [e]; omega
  · obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b + 1 := ⟨B / 2, by omega⟩
    have e : 2 * a * (2 * a) - 2 * a * (2 * b + 1) + (2 * b + 1) * (2 * b + 1) =
        2 * (2 * a * a - 2 * a * b - a + 2 * b * b + 2 * b) + 1 := by grind
    rw [e]; omega
  · obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a + 1 := ⟨A / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by omega⟩
    have e : (2 * a + 1) * (2 * a + 1) - (2 * a + 1) * (2 * b) + 2 * b * (2 * b) =
        2 * (2 * a * a + 2 * a - 2 * a * b - b + 2 * b * b) + 1 := by grind
    rw [e]; omega
  · obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a + 1 := ⟨A / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b + 1 := ⟨B / 2, by omega⟩
    have e : (2 * a + 1) * (2 * a + 1) - (2 * a + 1) * (2 * b + 1) + (2 * b + 1) * (2 * b + 1) =
        2 * (2 * a * a + a - 2 * a * b + 2 * b * b + b) + 1 := by grind
    rw [e]; omega

/-! ## Models -/

/-- the first `v < top` with `p v` -/
def first (top : Nat) (p : Nat → Bool) : Nat := ((List.range top).find? p).getD top

/-- `p` is prime -/
def isPrime (p : Nat) : Bool := 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

/-- the hypotheses of `phase` at the line of `u`, with `x` and `h` found as in (19) -/
def lineOk (n b w u : Nat) : Bool :=
  let m := (List.range (n + 1)).foldl (fun acc p =>
    if isPrime p && n % p == 0 && (u - 1) % p != 0 then acc * p else acc) 1
  let n1 := n / m
  let x := first (3 * m) fun x => x % 3 == 2 &&
    (((x : Int) * (1 - (u : Int)) - ((u * w : Nat) - (w * w : Nat) : Int)) % m == 0)
  let h := first (2 * m) fun h => h % 2 == 1 && (((h : Int) * (1 - (u : Int)) - (1 + (u : Int))) % m == 0)
  let c := (b * b + 3) / (4 * n * n)
  (b * b + 3) % (4 * n * n) == 0 && m % 6 == 1 && n1 % 6 == 1 && x < 3 * m && h < 2 * m && c % 2 == 1 &&
    ((3 * h : Int) - (1 - 2 * (x : Int)) * b) % m == 0

/-- **Models.** The hypotheses hold at every line of `n = 7`, 13, 19 and 91. -/
theorem models : [(7, 37, 4), (13, 45, 9), (19, 137, 11), (91, 10523, 74)].all (fun (n, b, w) =>
    (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n b w (u + 1)) = true := by decide +kernel

end ThetaLaws.Hex181
