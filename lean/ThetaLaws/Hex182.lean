import ThetaLaws.Hex181

/-!
# Law (182): the lines of `y² = x³ + 4` over `ℚ(√-3)`

Core Lean only, no Mathlib. `proofs/composite-19.md`, "## Law (182)". The lines are those of (19) at composite
`n`: `β = mj + kn'(x + ω)` with `m ≡ n' ≡ 1 (mod 6)` and `x ≡ 2 (mod 3)`. `E_c(𝔟)` weighs the `β ≡ ζ (mod 2√-3)`,
`ζ³ = 1`, by `ζ̄^c ω^{j(β)}` with `β ≡ ω^{j(β)} (mod 3)`, and `E¹⁶_c` by `ζ̄^c ω^{2j(β)}`. With the Borweins'
`B(v) = Σ_γ ω^{-(γ mod √-3)} e(Nγ v)` and `B₁` its sum over `γ ≡ 1 (mod 2)`, the claims per line are
`(2√3m/π) E_c = 2 conj B(2z/3) ± 2√3 η conj B₁(z/6)` at `c = 1, 2`, `E_0 = E¹⁶_1 = E¹⁶_2 = 0`, and
`(√2/3^{1/4})(m/n) T_u = conj B(2z/3) - η conj B₁(z/6)`.

* `cube_class`, `rotation`: `β` is `≡ 1 (mod √-3)` exactly at `j ≡ 1 (mod 3)`, and then `j(β) ≡ k (mod 3)`.
  Multiplying by `ω` moves both `ζ` and `j(β)` by one, so `E_c(ω𝔟) = ω^{2-c} E_c(𝔟)`.
* `table`: Lipschitz's coefficient of `e(rkz/6)` in `(2√3/π) Σ ζ^c ω^{-ek}/(j + kz)`, computed in `ℤ[ω]` from the
  weights mod 6, is `2ψ(r - 2ek)` times `1` at even `k`, `-1` at even `r` and odd `k`, and `(-1)^{c+x} √-3` at odd
  `r` and `k`; at `c = 0` the last two are `2` and `0`. Here `ψ(r) = 2 sin(πr/3)/√3`.
* `hecke_constant`: Hecke's correction is `1` for `E_1, E_2` and `-1` for `E_0, E¹⁶_1, E¹⁶_2`, and the column
  `k = 0` gives `1`, so the constant terms are `2` and `0`.
* `expansion`, `vanishing`: the sums over `rk = N` match `2 B(N/4)` and `±2√3 B₁(N)` for `N ≤ 200`, and vanish
  for the zero classes for `N ≤ 300`.
* `norm_alpha`, `class_even`, `class_weight`: with `3B'² + 1 = 4n²C`, `α₁ = -t + (tB' - nM)√-3` has norm
  `n(4nCt² - 6B'tM + 3nM²)`; it is `≡ 0 (mod 2)` exactly at even `M`, and `≡ -t (mod √-3)`.
* `phase`: with `s = -hn't + mK ≡ t (mod 2)` and `h - (1 - 2x)B' = mH`, `12m` divides
  `6Ms + (2x - 1)n' N(γ) - 3m(2x - 1)M²`, so the phase is `i^{(2x-1)M²}`, which is `-η` at odd `M`, times that of
  `conj e(N(γ) z/6)`.
* `models`: the hypotheses at every line of `n = 7`, 13, 19 and 91, by decide.

Hecke's limit, Lipschitz's formula, Poisson summation, the values `L(0, χ₋₃) = 1/3`, and the coefficients of `B`
from the proof of (20), which give `expansion` at every `N`, stay hypotheses.
-/

namespace ThetaLaws.Hex182

open ThetaLaws (ZW)

/-! ## Cube roots and the class mod 3 -/

/-- **Classes mod 3.** With `m ≡ n' ≡ 1 (mod 6)` and `x ≡ 2 (mod 3)`, `β = (mj + kn'x) + kn'ω` has
`a + b ≡ j (mod 3)`, and at `j ≡ 1 (mod 3)` it is `≡ ω^k (mod 3)`: `a ≡ 1 + 2k` and `b ≡ k`. -/
theorem cube_class {m n1 x j k : Int} (hm : m % 6 = 1) (hn : n1 % 6 = 1) (hx : x % 3 = 2) :
    (m * j + k * n1 * x + k * n1) % 3 = j % 3 ∧
      (j % 3 = 1 → (m * j + k * n1 * x) % 3 = (1 + 2 * k) % 3 ∧ (k * n1) % 3 = k % 3) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 6 * M + 1 := ⟨m / 6, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n1 = 6 * N + 1 := ⟨n1 / 6, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, x = 3 * X + 2 := ⟨x / 3, by omega⟩
  have e1 : (6 * M + 1) * j + k * (6 * N + 1) * (3 * X + 2) + k * (6 * N + 1) =
      j + 3 * (2 * M * j + 6 * k * N * X + 6 * k * N + k * X + k) := by grind
  have e2 : (6 * M + 1) * j + k * (6 * N + 1) * (3 * X + 2) =
      j + 2 * k + 3 * (2 * M * j + 6 * k * N * X + 4 * k * N + k * X) := by grind
  have e3 : k * (6 * N + 1) = k + 3 * (2 * k * N) := by grind
  rw [e1, e2, e3]
  omega

/-- the cube root `ζ ≡ β (mod 2)` as an exponent: `1, ω, ω²` at `(a, b) ≡ (1, 0), (0, 1), (1, 1)` -/
def zidx (a b : Int) : Int := if a % 2 = 1 ∧ b % 2 = 0 then 0 else if a % 2 = 0 ∧ b % 2 = 1 then 1 else 2

/-- `j(β)` with `β ≡ ω^j (mod 3)`, at `(a, b) ≡ (1, 0), (0, 1), (2, 2) (mod 3)` -/
def jidx (a b : Int) : Int := if a % 3 = 1 ∧ b % 3 = 0 then 0 else if a % 3 = 0 ∧ b % 3 = 1 then 1 else 2

/-- **Rotation.** For `β = a + bω` prime to 2 with `β ≡ 1 (mod √-3)`, `ωβ = -b + (a - b)ω` has the same property,
and its `ζ` and `j` are those of `β` moved by one. So the weight `ζ̄^c ω^{ej}/β̄` gains `ω^{-c} ω^e ω`. -/
theorem rotation : (List.range 6).all (fun a => (List.range 6).all fun b =>
    let a : Int := a
    let b : Int := b
    !((a + b) % 3 == 1 && !(a % 2 == 0 && b % 2 == 0)) ||
      ((-b + (a - b)) % 3 == 1 && zidx (-b) (a - b) == (zidx a b + 1) % 3 &&
        jidx (-b) (a - b) == (jidx a b + 1) % 3)) = true := by decide

/-! ## The expansion -/

/-- `ω^k` -/
def wpow (k : Int) : ZW := if k % 3 = 0 then ⟨1, 0⟩ else if k % 3 = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

/-- `ζ₆^k` with `ζ₆ = 1 + ω = e^{πi/3}` -/
def zeta6 (k : Int) : ZW :=
  if k % 6 = 0 then ⟨1, 0⟩ else if k % 6 = 1 then ⟨1, 1⟩ else if k % 6 = 2 then ⟨0, 1⟩
  else if k % 6 = 3 then ⟨-1, 0⟩ else if k % 6 = 4 then ⟨-1, -1⟩ else ⟨0, -1⟩

/-- the weight `ζ^c ω^{-ek}` of `1/(j + kz)` at `j = a`, for `β ≡ (a + kx) + kω (mod 2)` prime to 2 and
`a ≡ 1 (mod 3)`: the conjugate of the weight of `1/β̄` -/
def weight (c e x a k : Int) : ZW :=
  if a % 3 = 1 ∧ ¬((a + k * x) % 2 = 0 ∧ k % 2 = 0) then wpow (c * zidx (a + k * x) k) * wpow (-e * k) else ⟨0, 0⟩

/-- `Σ_{a mod 6} weight(a, k) ζ₆^{ra} - weight(a, -k) ζ₆^{-ra}`, Lipschitz's coefficient of `e(rkz/6)` over
`-2πi/6` -/
def tab (c e x r k : Int) : ZW :=
  (List.range 6).foldl (fun acc (a : Nat) =>
    let a : Int := a
    acc + (weight c e x a k * zeta6 (r * a) - weight c e x a (-k) * zeta6 (-r * a))) ⟨0, 0⟩

/-- `ψ(r) = 2 sin(πr/3)/√3` -/
def psi (r : Int) : Int := if r % 6 = 1 ∨ r % 6 = 2 then 1 else if r % 6 = 4 ∨ r % 6 = 5 then -1 else 0

/-- the claimed coefficient, halved, as an element of `ℤ[ω]` with `√-3 = 1 + 2ω` -/
def hform (c e x r k : Int) : ZW :=
  psi (r - 2 * e * k) •
    (if k % 2 = 0 then (⟨1, 0⟩ : ZW)
    else if r % 2 = 0 then (if c = 0 then ⟨2, 0⟩ else ⟨-1, 0⟩)
    else if c = 0 then ⟨0, 0⟩
    else ((if (c + x) % 2 = 0 then 1 else -1 : Int) • (⟨1, 2⟩ : ZW)))

/-- **Lipschitz's table.** `(2√3/π)(-2πi/6) tab = 2 hform` for `c, x, r, k` mod their periods and `e = 1, 2`, that
is `3 hform = -√-3 tab` in `ℤ[ω]`. -/
theorem table : [0, 1, 2].all (fun c => [1, 2].all fun e => [0, 1].all fun x =>
    (List.range 6).all fun r => (List.range 6).all fun k =>
      (3 : Int) • hform c e x r k == -((⟨1, 2⟩ : ZW) * tab c e x r k)) = true := by decide +kernel

/-- `Σ_{a=1}^{5} (3 - a) Σ_j weight(j, a)`, which is `-9/(√-3)` times Hecke's correction in units of `2√3/π` -/
def heckeSum (c e x : Int) : ZW :=
  (List.range 5).foldl (fun acc (a : Nat) =>
    let a : Int := a + 1
    acc + (3 - a) • (List.range 6).foldl (fun s (j : Nat) => s + weight c e x j a) ⟨0, 0⟩) ⟨0, 0⟩

/-- **Constants.** The column `k = 0` has weight 1 at `j ≡ 1` and 0 elsewhere mod 6, which gives
`(π/6) cot(π/6) = π/(2√3)`, so `1`. Hecke's correction `-(√-3/9) heckeSum` is `1` for `E_1, E_2` and `-1` for
`E_0`, `E¹⁶_1`, `E¹⁶_2`. -/
theorem hecke_constant :
    [0, 1, 2].all (fun c => [1, 2].all fun e => [0, 1].all fun x =>
      (List.range 6).all fun a => weight c e x a 0 == (if a = 1 then ⟨1, 0⟩ else ⟨0, 0⟩)) = true ∧
    [1, 2].all (fun c => [0, 1].all fun x => -((⟨1, 2⟩ : ZW) * heckeSum c 1 x) == ⟨9, 0⟩) = true ∧
    [0, 1].all (fun x => -((⟨1, 2⟩ : ZW) * heckeSum 0 1 x) == ⟨-9, 0⟩ &&
      -((⟨1, 2⟩ : ZW) * heckeSum 1 2 x) == ⟨-9, 0⟩ && -((⟨1, 2⟩ : ZW) * heckeSum 2 2 x) == ⟨-9, 0⟩) = true := by
  decide +kernel

/-- `Σ_{rk = N} hform(r, k)` -/
def lip (c e x : Int) (N : Nat) : ZW :=
  (List.range (N + 1)).foldl (fun acc r =>
    if r ≠ 0 ∧ N % r = 0 then acc + hform c e x r (N / r) else acc) ⟨0, 0⟩

/-- `2` times the coefficient of `B` at `N`, or of `B₁` when `odd`: `Σ_γ (2 if √-3 ∣ γ else -1)`, as
`ω^{-r} + ω^{r} = 2` or `-1` -/
def bTwice (odd : Bool) (N : Nat) : Int :=
  (List.range 35).foldl (fun acc (a : Nat) => (List.range 35).foldl (fun acc (b : Nat) =>
    let a : Int := a - 17
    let b : Int := b - 17
    if a * a - a * b + b * b = N ∧ (!odd || (a % 2 = 1 ∧ b % 2 = 0)) then
      acc + (if (a + b) % 3 = 0 then 2 else -1)
    else acc) acc) 0

/-- **Expansion.** For `1 ≤ N ≤ 200`, `c = 1, 2` and `x` mod 2, twice the coefficient of `e(Nz/6)` is
`2 B(N/4)` at `4 ∣ N`, `(-1)^{c+x} 2√3 B₁(N)` at odd `N`, and 0 at `N ≡ 2 (mod 4)`. -/
theorem expansion : (List.range 200).all (fun N =>
    let N := N + 1
    [1, 2].all fun c => [0, 1].all fun x =>
      (2 : Int) • lip c 1 x N ==
        (⟨if N % 4 = 0 then bTwice false (N / 4) else 0, 0⟩ : ZW) +
          (if N % 2 = 1 then ((if (c + x) % 2 = 0 then 1 else -1 : Int) * bTwice true N) • (⟨1, 2⟩ : ZW)
          else ⟨0, 0⟩)) = true := by decide +kernel

/-- **Vanishing.** For `1 ≤ N ≤ 300`, the coefficients of `E_0` and of `E¹⁶_1`, `E¹⁶_2` are 0. -/
theorem vanishing : (List.range 300).all (fun N =>
    [0, 1].all fun x => lip 0 1 x (N + 1) == ⟨0, 0⟩ && lip 1 2 x (N + 1) == ⟨0, 0⟩ &&
      lip 2 2 x (N + 1) == ⟨0, 0⟩) = true := by decide +kernel

/-! ## The Poisson step -/

/-- **Norm.** With `3B'² + 1 = 4n²C` and `e = tB' - nM`, `α₁ = (e - t) + 2eω = -t + e√-3` has
`N(α₁) = t² + 3e² = n(4nCt² - 6B'tM + 3nM²)`. -/
theorem norm_alpha {t M n B C : Int} (hB : 3 * B * B + 1 = 4 * n * n * C) :
    ZW.norm ⟨(t * B - n * M) - t, 2 * (t * B - n * M)⟩ = n * (4 * n * C * t * t - 6 * B * t * M + 3 * n * M * M) := by
  unfold ZW.norm
  dsimp only
  have E : 3 * B * B + 1 - 4 * n * n * C = 0 := by omega
  have key : ((t * B - n * M) - t) * ((t * B - n * M) - t) - ((t * B - n * M) - t) * (2 * (t * B - n * M)) +
      2 * (t * B - n * M) * (2 * (t * B - n * M)) - n * (4 * n * C * t * t - 6 * B * t * M + 3 * n * M * M) =
      t * t * (3 * B * B + 1 - 4 * n * n * C) := by grind
  rw [E] at key
  omega

/-- **Even class.** With `B'` and `n` odd, `α₁ ≡ 0 (mod 2)` exactly at even `M`. -/
theorem class_even {t M n B : Int} (hB : B % 2 = 1) (hn : n % 2 = 1) :
    ((t * B - n * M) - t) % 2 = 0 ↔ M % 2 = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b + 1 := ⟨B / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
  have e : (t * (2 * b + 1) - (2 * c + 1) * M) - t = 2 * (t * b - c * M) - M := by grind
  rw [e]
  omega

/-- **Weight.** `α₁ ≡ -t (mod √-3)`: `a + b ≡ -t (mod 3)`. -/
theorem class_weight (t e : Int) : ((e - t) + 2 * e) % 3 = (-t) % 3 := by omega

/-- **The phase.** With `n = mn'`, `s = -hn't + mK ≡ t (mod 2)`, `h - (1 - 2x)B' = mH`, `x ≡ 2 (mod 3)` and
`m, n', h, B'` odd, `12m` divides `6Ms + (2x - 1)n' N(γ) - 3m(2x - 1)M²` for `N(γ) = 4nCt² - 6B'tM + 3nM²`. -/
theorem phase {m n1 h B x C M t s K H : Int} (hs : s = -h * n1 * t + m * K) (hH : h - (1 - 2 * x) * B = m * H)
    (hx : x % 3 = 2) (hm : m % 2 = 1) (hn : n1 % 2 = 1) (hh : h % 2 = 1) (hB : B % 2 = 1)
    (hst : s % 2 = t % 2) :
    (6 * M * s + (2 * x - 1) * n1 * (4 * (m * n1) * C * t * t - 6 * B * t * M + 3 * (m * n1) * M * M) -
      3 * m * (2 * x - 1) * M * M) % (12 * m) = 0 := by
  have hK := Hex181.k_even hm hn hh hs hst
  obtain ⟨K2, rfl⟩ : ∃ K2, K = 2 * K2 := ⟨K / 2, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, x = 3 * X + 2 := ⟨x / 3, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, h = 2 * d + 1 := ⟨h / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b + 1 := ⟨B / 2, by omega⟩
  have hHe : H % 2 = 0 := by
    have e : 2 * d + 1 - (1 - 2 * (3 * X + 2)) * (2 * b + 1) = 2 * (d + 6 * X * b + 3 * X + 3 * b + 2) := by grind
    have e2 : (2 * a + 1) * H = 2 * (a * H) + H := by grind
    rw [e, e2] at hH
    omega
  obtain ⟨H2, rfl⟩ : ∃ H2, H = 2 * H2 := ⟨H / 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n1 = 2 * N + 1 := ⟨n1 / 2, by omega⟩
  subst hs
  have E1 : 2 * d + 1 - (1 - 2 * (3 * X + 2)) * (2 * b + 1) - (2 * a + 1) * (2 * H2) = 0 := by omega
  have key : 6 * M * (-(2 * d + 1) * (2 * N + 1) * t + (2 * a + 1) * (2 * K2)) +
      (2 * (3 * X + 2) - 1) * (2 * N + 1) * (4 * ((2 * a + 1) * (2 * N + 1)) * C * t * t -
        6 * (2 * b + 1) * t * M + 3 * ((2 * a + 1) * (2 * N + 1)) * M * M) -
      3 * (2 * a + 1) * (2 * (3 * X + 2) - 1) * M * M -
      12 * (2 * a + 1) * (M * (K2 - (2 * N + 1) * t * H2) + (2 * X + 1) * (2 * N + 1) * (2 * N + 1) * C * t * t +
        3 * (2 * X + 1) * M * M * (N * N + N)) =
      -6 * M * (2 * N + 1) * t * (2 * d + 1 - (1 - 2 * (3 * X + 2)) * (2 * b + 1) - (2 * a + 1) * (2 * H2)) := by
    grind
  rw [E1] at key
  simp only [Int.mul_zero] at key
  exact Int.emod_eq_zero_of_dvd ⟨M * (K2 - (2 * N + 1) * t * H2) +
    (2 * X + 1) * (2 * N + 1) * (2 * N + 1) * C * t * t + 3 * (2 * X + 1) * M * M * (N * N + N), by omega⟩

/-! ## Models -/

/-- the hypotheses of `phase` and `norm_alpha` at the line of `u`, with `x` and `h` as in (19) and
`B ≡ 3 (mod 6)`, `B ≡ b (mod n²)` -/
def lineOk (n b w u : Nat) : Bool :=
  let m := (List.range (n + 1)).foldl (fun acc p =>
    if Hex181.isPrime p && n % p == 0 && (u - 1) % p != 0 then acc * p else acc) 1
  let n1 := n / m
  let x := Hex181.first (3 * m) fun x => x % 3 == 2 &&
    (((x : Int) * (1 - (u : Int)) - ((u * w : Nat) - (w * w : Nat) : Int)) % m == 0)
  let h := Hex181.first (2 * m) fun h => h % 2 == 1 && (((h : Int) * (1 - (u : Int)) - (1 + (u : Int))) % m == 0)
  let B := Hex181.first (6 * n * n) fun B => B % 6 == 3 && ((B : Int) - b) % (n * n) == 0
  let B1 := B / 3
  m % 6 == 1 && n1 % 6 == 1 && x < 3 * m && h < 2 * m && B < 6 * n * n && B1 % 2 == 1 &&
    (3 * B1 * B1 + 1) % (4 * n * n) == 0 && ((h : Int) - (1 - 2 * (x : Int)) * B1) % m == 0

/-- **Models.** The hypotheses hold at every line of `n = 7`, 13, 19 and 91. -/
theorem models : [(7, 37, 4), (13, 45, 9), (19, 137, 11), (91, 10523, 74)].all (fun (n, b, w) =>
    (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n b w (u + 1)) = true := by decide +kernel

end ThetaLaws.Hex182
