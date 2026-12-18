/-!
# Law (178): the `L` line over `ℚ(i)` at every character

Core Lean only, no Mathlib. `proofs/gaussian-lines.md`. Let `n` be squarefree with every prime `≡ 1 (mod 4)`,
`b² ≡ -1 (mod n²)`, `w = (b + i)/(16n²)` and `i ≡ b (mod q)`. `ψ_κ(β) = i^{κc/2} β` at primary `β = a + ci`, for
`y² = x³ - x`, `y² = x³ - 2x`, `y² = x³ + x` and `y² = x³ + 2x` at `κ = 0, 1, 2, 3`. For `u ∈ (ℤ/n)*` the line has
`m = ∏_{p ∤ u - 1} p`, `n' = n/m`, `h ≡ (1 + u)/(1 - u) (mod m)`, `x` odd with `x ≡ bh (mod m)`,
`𝔟 = mℤ + n'(x + i)ℤ` and `z = n'(x + i)/m`. Gaussian integers are pairs `(a, c)`.

* `line_member`: `β = mj + kn'(x + i)` has `β̄ ≡ uβ (mod q)`.
* `primary_line`, `line_weight`: as `x` is odd and `m ≡ n' ≡ 1 (mod 4)`, `β` is primary exactly when `k = 2k₁` and
  `j ≡ 1 (mod 4)`, and then `i^{κc/2} = i^{κk₁}`.
* `ideal_mul`, `ideal_norm`: with `β₀ = b + i` and `b² + 1 = n²c`, `iβ₀ = bβ₀ - n²c` and `in = nβ₀ - nb`, so
  `nℤ + β₀ℤ` is an ideal, of norm `n`; `N(tβ₀ - nM) = n(nct² - 2bMt + nM²)`.
* `odd_cancel`: over `k ≡ l ≡ 1 (mod 4)`, `L = (k + l)/2 ≡ 1 + 2t (mod 4)`, and the frequencies `M` and `-M` at `t`
  and `-t` have phases `e(ML/(4m))` that differ by `-1` when `M` is odd. So only `M = 2M₁` stay.
* `phase_odd`: at `b` odd (`c` even) `2m ∣ M₁L + n'x N(γ)`, the phase of `conj Θ(z/2)`; `phase_odd_x`: with `x`
  even it fails.
* `phase_even`: at `b` even (`c` odd) `2m ∣ M₁L + mt + n'x N(γ)`, so the phase carries `(-1)^t`, and
  `t = Im(tβ₀ - nM₁)`; `im_parity`: at a generator `μ ≡ 1 (mod 2)`, `Im(μγ) ≡ Im γ (mod 2)`. That is the phase
  of `conj Θ'(z/2)`, `Θ'(w) = Σ (-1)^q e(N(p + qi) w)`. `phase_even_sign`: without `(-1)^t` it fails.
* `orbit_cancel`, `pm_phase`, `norm_two`, `phase_plain`: over all `k, l` at `8w`, `b` odd, `iα` has frequency
  `M' = ntc - bM` and phase `-1` times that of `α` when `M` is odd, while `-α` has the same; at `M = 2M₁`,
  `N(α) = 2n N(γ)` and `2m ∣ 2M₁s + (n'x + m) N(γ)`, the phase of `conj Θ(z/2 + 1/2)`.
* `expansion_coeffs`: `Σ_{j ≡ 1 (4)} w(k)/(j + kτ)` summed over `k` has coefficients `π Σ_{rk = N} χ(r)`,
  `π Σ χ(r - k)`, `π Σ (-1)^k χ(r)` and `π Σ χ(r + k)` at `w(k) = i^{-κk}`, `χ = χ_{-4}`. They are `π r(N)/4`, `0`,
  `π (-1)^N r(N)/4` and `π r'(N)/2`, with `r(N) = #{p² + q² = N}` and `r'(N) = Σ_{p² + q² = N} (-1)^q`, and
  `r'(N) = [2 ∣ N] (-1)^{N/2} r(N/2)`, for `N ≤ 300`.
* `hecke_constants`: Hecke's constant `(π/4)(w(0) - (i/2)(w(1) - w(3)))` is `π/4`, `0`, `π/4` and `π/2`.
* `exponent_line`: the constants of the Poisson step, the expansion, the line and the sum.

Hecke's limit, Lipschitz's formula, Poisson summation, primary generators of ideals of `ℤ[i]`, the cancellation of the
`β` and `(k, l)` that share a prime with `n`, Jacobi's `r(N)` and `θ₃θ₄(q) = θ₄(q²)²` past 300 stay hypotheses.
-/

namespace ThetaLaws.Gaussian

theorem odd_mul {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]; decide

theorem even_mul_succ (t : Int) : (t * (t + 1)) % 2 = 0 := by
  obtain ⟨k, hk | hk⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
  · have : t * (t + 1) = 2 * (k * (2 * k + 1)) := by subst hk; grind
    rw [this]; exact Int.mul_emod_right _ _
  · have : t * (t + 1) = 2 * ((2 * k + 1) * (k + 1)) := by subst hk; grind
    rw [this]; exact Int.mul_emod_right _ _

theorem mul_one_mod4 {m j : Int} (hm : m % 4 = 1) : (m * j) % 4 = j % 4 := by
  rw [Int.mul_emod, hm]; simp

theorem odd_of_mul {m A : Int} (h : (m * A) % 2 = 1) : A % 2 = 1 := by
  rcases (by omega : A % 2 = 0 ∨ A % 2 = 1) with h0 | h0
  · rw [Int.mul_emod, h0] at h; simp at h
  · exact h0

/-- `L = -2hn't + mA` odd makes `A` odd. -/
theorem odd_coeff {m n' h t A L : Int} (hL : L = -(2 * h * n' * t) + m * A) (hLo : L % 2 = 1) : A % 2 = 1 := by
  have e : L = -(2 * (h * n' * t)) + m * A := by rw [hL]; grind
  exact odd_of_mul (m := m) (by omega)

/-- **Membership.** With `h(1 - u) = 1 + u + mA` and `x = bh + mB`, `a = mj + kn'x` and `c = kn'` have
`a(1 - u) ≡ cb(1 + u) (mod m)`. -/
theorem line_member {m n' u b h x j k A B : Int} (hh : h * (1 - u) = 1 + u + m * A) (hx : x = b * h + m * B) :
    ((m * j + k * n' * x) * (1 - u) - k * n' * b * (1 + u)) % m = 0 := by
  have e : (m * j + k * n' * x) * (1 - u) - k * n' * b * (1 + u) =
      m * (j * (1 - u) + k * n' * B * (1 - u)) + k * n' * b * (h * (1 - u) - (1 + u)) := by rw [hx]; grind
  rw [e, hh]
  have : m * (j * (1 - u) + k * n' * B * (1 - u)) + k * n' * b * (1 + u + m * A - (1 + u)) =
      m * (j * (1 - u) + k * n' * B * (1 - u) + k * n' * b * A) := by grind
  rw [this]; exact Int.mul_emod_right _ _

/-- **Primary.** At `x` odd and `m ≡ 1 (mod 4)`, `a = mj + 2k₁n'x`, `c = 2k₁n'` is primary (`a` odd,
`a + c ≡ 1 (mod 4)`) exactly when `j ≡ 1 (mod 4)`. -/
theorem primary_line {m n' x j k₁ : Int} (hm : m % 4 = 1) (hx : x % 2 = 1) :
    ((m * j + 2 * k₁ * n' * x) % 2 = 1 ∧ (m * j + 2 * k₁ * n' * x + 2 * k₁ * n') % 4 = 1) ↔ j % 4 = 1 := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 2 * X + 1 := ⟨x / 2, by omega⟩
  have e : m * j + 2 * k₁ * n' * (2 * X + 1) + 2 * k₁ * n' = m * j + 4 * (k₁ * n' * (X + 1)) := by grind
  have e2 : m * j + 2 * k₁ * n' * (2 * X + 1) = m * j + 2 * (k₁ * n' * (2 * X + 1)) := by grind
  have h4 := mul_one_mod4 (j := j) hm
  rw [e, e2]
  omega

/-- **Odd `k` is not primary**: `c = kn'` is odd. -/
theorem odd_not_primary {n' k : Int} (hn : n' % 2 = 1) (hk : k % 2 = 1) : (k * n') % 2 = 1 := odd_mul hk hn

/-- **The weight.** At `n' ≡ 1 (mod 4)`, `κk₁n' ≡ κk₁ (mod 4)`, so `i^{κc/2} = i^{κk₁}`. -/
theorem line_weight {n' κ k₁ : Int} (hn : n' % 4 = 1) : (κ * (k₁ * n')) % 4 = (κ * k₁) % 4 := by
  have : κ * (k₁ * n') = n' * (κ * k₁) := by grind
  rw [this]; exact mul_one_mod4 hn

/-- **The ideal.** `i(b, 1) = (-1, b) = b(b, 1) - (n²c, 0)` and `i(n, 0) = (0, n) = n(b, 1) - (nb, 0)`. -/
theorem ideal_mul {n b c : Int} (hc : b * b + 1 = n * n * c) :
    (-1 : Int) = b * b - n * n * c ∧ b = b * 1 ∧ (0 : Int) = n * b - n * b ∧ n = n * 1 := by
  refine ⟨by omega, by grind, by grind, by grind⟩

/-- **The norm.** `N(tβ₀ - nM) = (tb - nM)² + t² = n(nct² - 2bMt + nM²)`. -/
theorem ideal_norm {n b c M t : Int} (hc : b * b + 1 = n * n * c) :
    (t * b - n * M) * (t * b - n * M) + t * t = n * (n * c * t * t - 2 * b * M * t + n * M * M) := by
  have e : (t * b - n * M) * (t * b - n * M) + t * t = t * t * (b * b + 1) - 2 * n * b * M * t + n * n * M * M := by
    grind
  rw [e, hc]; grind

/-- **The doubled norm.** With `b² + 1 = 2n²c'`, `N(tβ₀ - 2nM₁) = 2n(nc't² - 2bM₁t + 2nM₁²)`. -/
theorem norm_two {n b c M t : Int} (hc : b * b + 1 = 2 * n * n * c) :
    (t * b - 2 * n * M) * (t * b - 2 * n * M) + t * t = 2 * n * (n * c * t * t - 2 * b * M * t + 2 * n * M * M) := by
  have e : (t * b - 2 * n * M) * (t * b - 2 * n * M) + t * t =
      t * t * (b * b + 1) - 4 * n * b * M * t + 4 * n * n * M * M := by grind
  rw [e, hc]; grind

/-- **Odd frequencies cancel.** With `L = -2hn't + mA ≡ 1 + 2t` and `L' = 2hn't + mA' ≡ 1 - 2t (mod 4)`, the
classes of `t` and `-t`, and `m ≡ 1 (mod 4)`, `M(L + L') ≡ 2m (mod 4m)` at odd `M`: the phases `e(ML/(4m))` and
`e(-ML'/(4m))` of `(t, M)` and `(-t, -M)` differ by `-1`. -/
theorem odd_cancel {m n' h t A A' L L' M : Int} (hL : L = -(2 * h * n' * t) + m * A)
    (hL' : L' = 2 * h * n' * t + m * A') (h1 : L % 4 = (1 + 2 * t) % 4) (h2 : L' % 4 = (1 - 2 * t) % 4)
    (hm : m % 4 = 1) (hpos : 0 < m) (hM : M % 2 = 1) : (M * (L + L')) % (4 * m) = 2 * m := by
  have hs : L + L' = m * (A + A') := by rw [hL, hL']; grind
  have hA : (A + A') % 4 = 2 := by
    have := mul_one_mod4 (j := A + A') hm
    omega
  obtain ⟨P, hP⟩ : ∃ P, A + A' = 4 * P + 2 := ⟨(A + A') / 4, by omega⟩
  obtain ⟨R, hR⟩ : ∃ R, M = 2 * R + 1 := ⟨M / 2, by omega⟩
  have : M * (L + L') = 4 * m * (M * P + R) + 2 * m := by rw [hs, hP, hR]; grind
  rw [this, Int.add_comm, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- **The phase at `b` odd.** With `n = mn'`, `L = -2hn't + mA` odd, `xb + h = mR`, `n', x` odd and `c` even,
`2m ∣ M₁L + n'x N(γ)` for `N(γ) = nct² - 2bM₁t + nM₁²`. -/
theorem phase_odd {m n' x b h c M t L A R : Int} (hL : L = -(2 * h * n' * t) + m * A) (hR : x * b + h = m * R)
    (hLo : L % 2 = 1) (hn : n' % 2 = 1) (hx : x % 2 = 1) (hc : c % 2 = 0) :
    (M * L + n' * x * ((m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M)) % (2 * m) = 0 := by
  have hAo := odd_coeff hL hLo
  obtain ⟨α, hα⟩ : ∃ α, A = 2 * α + 1 := ⟨A / 2, by omega⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, c = 2 * γ := ⟨c / 2, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, n' * n' * x = 2 * W + 1 := by
    have := odd_mul (odd_mul hn hn) hx; exact ⟨(n' * n' * x) / 2, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P, M * (M + 1) = 2 * P := ⟨M * (M + 1) / 2, by have := even_mul_succ M; omega⟩
  have hxb : x * b = m * R - h := by omega
  have e1 : M * L + n' * x * ((m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M) =
      M * L + m * (n' * n' * x) * c * t * t - 2 * n' * M * t * (x * b) + m * (n' * n' * x) * M * M := by grind
  have e2 : M * L + m * (n' * n' * x) * c * t * t - 2 * n' * M * t * (x * b) + m * (n' * n' * x) * M * M =
      (2 * m) * (α * M + (n' * n' * x) * γ * t * t - n' * M * t * R + W * M * M + P) := by
    rw [hxb, hW, hL, hα, hγ]
    have : M * M = 2 * P - M := by grind
    grind
  rw [e1, e2]; exact Int.mul_emod_right _ _

/-- **`x` must be odd.** At `m = 5`, `n' = 1`, `b = 7`, `c = 2` (`49 + 1 = 25·2`), `h = 1`, `t = 0`, `A = 1` and
`M₁ = 1`, `x = 7` gives `0 (mod 10)` and `x = 2`, in the same class mod 5, gives 5. -/
theorem phase_odd_x :
    let m : Int := 5; let n' : Int := 1; let b : Int := 7; let c : Int := 2; let h : Int := 1; let t : Int := 0
    let A : Int := 1; let M : Int := 1; let L := -(2 * h * n' * t) + m * A
    let f := fun (x : Int) => (M * L + n' * x * ((m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M)) % (2 * m)
    b * b + 1 = (m * n') * (m * n') * c ∧ (7 * b + h) % m = 0 ∧ (2 * b + h) % m = 0 ∧ f 7 = 0 ∧ f 2 = 5 := by
  decide

/-- **The phase at `b` even.** As `phase_odd` with `c` odd: `2m ∣ M₁L + mt + n'x N(γ)`. -/
theorem phase_even {m n' x b h c M t L A R : Int} (hL : L = -(2 * h * n' * t) + m * A) (hR : x * b + h = m * R)
    (hLo : L % 2 = 1) (hn : n' % 2 = 1) (hx : x % 2 = 1) (hc : c % 2 = 1) :
    (M * L + m * t + n' * x * ((m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M)) % (2 * m) = 0 := by
  have hAo := odd_coeff hL hLo
  obtain ⟨α, hα⟩ : ∃ α, A = 2 * α + 1 := ⟨A / 2, by omega⟩
  obtain ⟨S, hS⟩ : ∃ S, n' * n' * x * c = 2 * S + 1 := by
    have := odd_mul (odd_mul (odd_mul hn hn) hx) hc; exact ⟨(n' * n' * x * c) / 2, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, n' * n' * x = 2 * W + 1 := by
    have := odd_mul (odd_mul hn hn) hx; exact ⟨(n' * n' * x) / 2, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P, t * (t + 1) + M * (M + 1) = 2 * P :=
    ⟨(t * (t + 1) + M * (M + 1)) / 2, by have := even_mul_succ t; have := even_mul_succ M; omega⟩
  have hxb : x * b = m * R - h := by omega
  have e1 : M * L + m * t + n' * x * ((m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M) =
      M * L + m * t + m * (n' * n' * x * c) * t * t - 2 * n' * M * t * (x * b) + m * (n' * n' * x) * M * M := by
    grind
  have e2 : M * L + m * t + m * (n' * n' * x * c) * t * t - 2 * n' * M * t * (x * b) + m * (n' * n' * x) * M * M =
      (2 * m) * (α * M + S * t * t - n' * M * t * R + W * M * M + P) := by
    rw [hxb, hS, hW, hL, hα]
    have : t * t + M * M = 2 * P - t - M := by grind
    grind
  rw [e1, e2]; exact Int.mul_emod_right _ _

/-- **The sign is needed.** At `m = 5`, `n' = 1`, `b = 18`, `c = 13` (`324 + 1 = 25·13`), `x = 1`, `h = 2`
(`18 + 2 = 5·4`), `t = 1`, `A = 1` and `M₁ = 0`, `L = 1`, and `M₁L + mt + n'x N(γ) ≡ 0` while
`M₁L + n'x N(γ) ≡ 5 (mod 10)`. -/
theorem phase_even_sign :
    let m : Int := 5; let n' : Int := 1; let b : Int := 18; let c : Int := 13; let x : Int := 1; let h : Int := 2
    let t : Int := 1; let A : Int := 1; let M : Int := 0; let L := -(2 * h * n' * t) + m * A
    let N := (m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M
    b * b + 1 = (m * n') * (m * n') * c ∧ (x * b + h) % m = 0 ∧ L % 2 = 1 ∧
      (M * L + m * t + n' * x * N) % (2 * m) = 0 ∧ (M * L + n' * x * N) % (2 * m) = 5 := by
  decide

/-- **`t` is the imaginary part.** `tβ₀ - nM₁ = (tb - nM₁, t)`, and at `μ = (μ₁, μ₂)` with `μ₁` odd and `μ₂` even,
`Im(μγ) = μ₁γ₂ + μ₂γ₁ ≡ γ₂ (mod 2)`. -/
theorem im_parity {μ₁ μ₂ γ₁ γ₂ : Int} (h1 : μ₁ % 2 = 1) (h2 : μ₂ % 2 = 0) :
    (μ₁ * γ₂ + μ₂ * γ₁) % 2 = γ₂ % 2 := by
  rw [Int.add_emod, Int.mul_emod, h1, Int.mul_emod μ₂, h2]; simp

/-- **`-α` keeps the phase.** With `s = -hn't + mA ≡ t` and `s2 = hn't + mA2 ≡ t (mod 2)`, the classes of `t` and
`-t`, and `m` odd, `(-M)s2 ≡ Ms (mod 2m)`. -/
theorem pm_phase {m n' h t A A2 s s2 M : Int} (hs : s = -(h * n' * t) + m * A) (hs2 : s2 = h * n' * t + m * A2)
    (hp : s % 2 = t % 2) (hp2 : s2 % 2 = t % 2) (hm : m % 2 = 1) : (-M * s2 - M * s) % (2 * m) = 0 := by
  have e : s + s2 = m * (A + A2) := by rw [hs, hs2]; grind
  have hev : (A + A2) % 2 = 0 := by
    have h2 : (s + s2) % 2 = 0 := by omega
    rw [e] at h2
    rcases (by omega : (A + A2) % 2 = 0 ∨ (A + A2) % 2 = 1) with h0 | h0
    · exact h0
    · rw [Int.mul_emod, hm, h0] at h2; simp at h2
  obtain ⟨P, hP⟩ : ∃ P, A + A2 = 2 * P := ⟨(A + A2) / 2, by omega⟩
  have : -M * s2 - M * s = (2 * m) * (-(M * P)) := by
    have : -M * s2 - M * s = -(M * (s + s2)) := by grind
    rw [this, e, hP]; grind
  rw [this]; exact Int.mul_emod_right _ _

/-- **The orbit of `iα`.** `α = tβ₀ - nM` has `iα = (tb - nM)β₀ - n(ntc - bM)`, from `ideal_mul`. With
`s = -hn't + mA ≡ t` and `s' = -hn't' + mA' ≡ t' (mod 2)` at `t' = tb - nM`, `M' = ntc - bM`, `b² + 1 = n²c`,
`n = mn'`, `b` odd and `c` even, `M's' - Ms ≡ m (mod 2m)` at odd `M`: the phases `e(Ms/(2m))` of `α` and `iα`
are opposite. -/
theorem orbit_cancel {m n' b c h t M s s' A A' : Int} (hc : b * b + 1 = (m * n') * (m * n') * c)
    (hs : s = -(h * n' * t) + m * A) (hs' : s' = -(h * n' * (t * b - (m * n') * M)) + m * A')
    (hp : s % 2 = t % 2) (hp' : s' % 2 = (t * b - (m * n') * M) % 2) (hm : m % 2 = 1) (hpos : 0 < m)
    (hn : n' % 2 = 1) (hb : b % 2 = 1) (hce : c % 2 = 0) (hM : M % 2 = 1) :
    (((m * n') * t * c - b * M) * s' - M * s) % (2 * m) = m := by
  let K := -(h * n' * n' * t * c * (t * b - (m * n') * M)) + (m * n') * t * c * A' + h * n' * n' * M * t * (m * n') * c
    - h * n' * n' * b * M * M - b * M * A' - M * A
  -- b² ≡ -1 (mod m) makes the difference m·K
  have hK : ((m * n') * t * c - b * M) * s' - M * s = m * K := by
    have e : ((m * n') * t * c - b * M) * s' - M * s =
        m * K + h * n' * M * t * ((b * b + 1) - (m * n') * (m * n') * c) := by rw [hs, hs']; grind
    rw [e, hc]; grind
  -- mod 2: M' ≡ M ≡ 1 and s' ≡ t + 1, so the difference is odd
  have hpar : (((m * n') * t * c - b * M) * s' - M * s) % 2 = 1 := by
    have hc2 : ((m * n') * t * c) % 2 = 0 := by rw [Int.mul_emod, hce]; simp
    have hbM : (b * M) % 2 = 1 := odd_mul hb hM
    have hM' : ((m * n') * t * c - b * M) % 2 = 1 := by omega
    have htb : (t * b) % 2 = t % 2 := by rw [Int.mul_emod, hb]; simp
    have hnm : ((m * n') * M) % 2 = 1 := odd_mul (odd_mul hm hn) hM
    have hs'2 : s' % 2 = (t + 1) % 2 := by omega
    have e1 : (((m * n') * t * c - b * M) * s') % 2 = (t + 1) % 2 := by
      rw [Int.mul_emod, hM', hs'2]; simp
    have e2 : (M * s) % 2 = t % 2 := by rw [Int.mul_emod, hM, hp]; simp
    omega
  rw [hK] at hpar ⊢
  have hK2 : K % 2 = 1 := by rw [Int.mul_emod, hm] at hpar; omega
  obtain ⟨J, hJ⟩ : ∃ J, K = 2 * J + 1 := ⟨K / 2, by omega⟩
  rw [hJ]
  have : m * (2 * J + 1) = 2 * m * J + m := by grind
  rw [this, Int.add_comm, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- **Models.** The hypotheses of `odd_cancel` hold at `m = 5`, `n' = h = t = M = 1`, `L = 3`, `L' = 7`,
`A = A' = 1`, where `M(L + L') = 10 ≡ 2m (mod 20)`; those of `orbit_cancel` at `m = 5`, `n' = h = t = M = 1`,
`b = 7`, `c = 2`, `s = 9`, `s' = 8`, `A = A' = 2`, where `M's' - Ms = 15 ≡ m (mod 10)`. -/
theorem cancel_models :
    (3 : Int) = -(2 * 1 * 1 * 1) + 5 * 1 ∧ (7 : Int) = 2 * 1 * 1 * 1 + 5 * 1 ∧ (3 : Int) % 4 = (1 + 2 * 1) % 4 ∧
      (7 : Int) % 4 = (1 - 2 * 1) % 4 ∧ ((1 : Int) * (3 + 7)) % (4 * 5) = 2 * 5 ∧
    (7 : Int) * 7 + 1 = (5 * 1) * (5 * 1) * 2 ∧ (9 : Int) = -(1 * 1 * 1) + 5 * 2 ∧
      (8 : Int) = -(1 * 1 * (1 * 7 - (5 * 1) * 1)) + 5 * 2 ∧ (9 : Int) % 2 = 1 % 2 ∧
      (8 : Int) % 2 = (1 * 7 - (5 * 1) * 1) % 2 ∧
      ((((5 : Int) * 1) * 1 * 2 - 7 * 1) * 8 - 1 * 9) % (2 * 5) = 5 := by decide

/-- **The phase over all `k, l`.** At `M = 2M₁`, with `s = -hn't + mA`, `xb + h = mR` and `n'x + m = 2V` (`n', x, m`
odd), `2M₁s + (n'x + m) N(γ) = 2m(AM₁ + Vn'c't² + 2Vn'M₁² - bM₁t - n'M₁tR)` for
`N(γ) = nc't² - 2bM₁t + 2nM₁²`: the phase `e(M₁s/m)` is `(-1)^{N(γ)} e(-n'x N(γ)/(2m))`, that of
`conj Θ(z/2 + 1/2)`. -/
theorem phase_plain {m n' x b h c M t s A R V : Int} (hs : s = -(h * n' * t) + m * A) (hR : x * b + h = m * R)
    (hV : n' * x + m = 2 * V) :
    2 * M * s + (n' * x + m) * ((m * n') * c * t * t - 2 * b * M * t + 2 * (m * n') * M * M) =
      (2 * m) * (A * M + V * n' * c * t * t + 2 * V * n' * M * M - b * M * t - n' * M * t * R) := by
  have hxb : x * b = m * R - h := by omega
  have e1 : 2 * M * s + (n' * x + m) * ((m * n') * c * t * t - 2 * b * M * t + 2 * (m * n') * M * M) =
      2 * M * s + (n' * x + m) * ((m * n') * c * t * t + 2 * (m * n') * M * M) - 2 * m * b * M * t
        - 2 * n' * M * t * (x * b) := by grind
  rw [e1, hxb, hV, hs]; grind

/-- `n'x + m` is even at `n', x, m` odd. -/
theorem plain_even {m n' x : Int} (hm : m % 2 = 1) (hn : n' % 2 = 1) (hx : x % 2 = 1) : (n' * x + m) % 2 = 0 := by
  have := odd_mul hn hx; omega

/-! ## The expansion, coefficient by coefficient -/

/-- `χ_{-4}` -/
def chi (x : Int) : Int := if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

def divisors (N : Nat) : List Nat := (List.range (N + 1)).filter fun r => r ≠ 0 ∧ N % r = 0

def sumOver (N : Nat) (f : Nat → Int) : Int := (divisors N).foldl (fun (acc : Int) (r : Nat) => acc + f r) 0

/-- `Σ_{rk = N} χ(r)`, `Σ χ(r - k)`, `Σ (-1)^k χ(r)`, `Σ χ(r + k)`: the Lipschitz coefficients at `κ = 0, 1, 2, 3` -/
def coeff (κ N : Nat) : Int :=
  sumOver N fun r =>
    let k := N / r
    match κ with
    | 0 => chi r
    | 1 => chi ((r : Int) - k)
    | 2 => (if k % 2 = 0 then 1 else -1) * chi r
    | _ => chi ((r : Int) + k)

/-- `Σ_{p² + q² = N} ε(q)` over `p, q ≥ 0` with multiplicity, `ε = 1` or `(-1)^q`, for `N < 324` -/
def reps (alt : Bool) (N : Nat) : Int :=
  ((List.range 18).flatMap fun p => (List.range 18).map fun q => (p, q)).foldl
    (fun (acc : Int) pq => if pq.1 * pq.1 + pq.2 * pq.2 = N then
      acc + (if pq.1 = 0 then 1 else 2) * (if pq.2 = 0 then 1 else 2) *
        (if alt && pq.2 % 2 = 1 then -1 else 1) else acc) 0

def sgn (N : Nat) : Int := if N % 2 = 0 then 1 else -1

/-- every `1 ≤ N ≤ top`: `4c₀ = r`, `c₁ = 0`, `4c₂ = (-1)^N r`, `2c₃ = r'`, `r'(N) = [2 ∣ N] (-1)^{N/2} r(N/2)` -/
def checkExpansion (top : Nat) : Bool :=
  top < 324 && (List.range top).all fun i =>
    let N := i + 1
    4 * coeff 0 N == reps false N && coeff 1 N == 0 && 4 * coeff 2 N == sgn N * reps false N &&
      2 * coeff 3 N == reps true N &&
      reps true N == (if N % 2 = 0 then sgn (N / 2) * reps false (N / 2) else 0)

/-- **The expansion.** For `k ≥ 1`, `Σ_{j ≡ 1 (4)} 1/(j + kτ) = (π/4) cot(π(1 + kτ)/4)`, and with the terms at `-k`
the coefficient of `e(Nτ/4)` is `(π/4)(-2i) Σ_{rk = N} (w(k) i^r - w(-k) i^{-r})`; with `i^r - i^{-r} = 2iχ(r)` it
is `π` times `coeff κ N`. So `G_κ(τ) = Σ_{j ≡ 1 (4), k} i^{-κk}/(j + kτ)` is `(π/4) Θ(τ/4)`, `0`,
`(π/4) Θ(τ/4 + 1/2)` and `(π/2) Θ'(τ/4) = (π/2) Θ(τ/2 + 1/2)` as the coefficients agree, for `N ≤ 300`. -/
theorem expansion_coeffs : checkExpansion 300 = true := by decide +kernel

/-! ## Hecke's constant -/

/-- `i^e` as a pair -/
def ipow (e : Nat) : Int × Int := match e % 4 with | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)

/-- `w(k) = i^{-κk}` -/
def wt (κ k : Nat) : Int × Int := ipow (16 - κ * k)

/-- `2w(0) - i(w(1) - w(3))`, twice Hecke's constant over `π/4` -/
def heckeConst (κ : Nat) : Int × Int :=
  let d := ((wt κ 1).1 - (wt κ 3).1, (wt κ 1).2 - (wt κ 3).2)
  (2 * (wt κ 0).1 + d.2, 2 * (wt κ 0).2 - d.1)

/-- **Hecke's constant** `(π/4)(w(0) - (i/2)(w(1) - w(3)))` is `π/4`, `0`, `π/4` and `π/2` at `κ = 0, 1, 2, 3`, the
constant terms of `(π/4) Θ`, `0`, `(π/4) Θ` and `(π/2) Θ'`. -/
theorem hecke_constants :
    heckeConst 0 = (2, 0) ∧ heckeConst 1 = (0, 0) ∧ heckeConst 2 = (2, 0) ∧ heckeConst 3 = (4, 0) := by decide

/-! ## The constants, as exponents of 2 in halves -/

/-- Poisson over `L` mod `4m` with `∫ e^{-πL²/(4n²)} = 2n` gives `n/(2m)`: `2^{(2 - 4)/2}`. Over `s` mod `2m` with
`∫ e^{-πs²/(2n²)} = √2 n` it gives `n/(√2 m)`: `2^{(1 - 2)/2}`. The expansions `π/(4m)`, `π/(2m)`, `π/(4m)` give
`T_u = 2^{(-2 + 4)/2} n/π`, `2^{(-2 + 2)/2} n/π` and `2^{(-1 + 4)/2} n/π`, so `L = (π/n)` times
`2^{-1}`, `2^0` and `2^{-3/2}` of `|S|²`, `|S|²` and `|θ|²`. -/
theorem exponent_line : ((2 : Int) - 4, (1 : Int) - 2) = (-2, -1) ∧
    ((-2 : Int) + 4, (-2 : Int) + 2, (-1 : Int) + 4) = (2, 0, 3) ∧
      (-(2 : Int), -(0 : Int), -(3 : Int)) = (-2, 0, -3) := by
  decide

end ThetaLaws.Gaussian
