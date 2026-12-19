import ThetaLaws.Hex182

/-!
# Law (183): law (20) at squarefree `n`, the lines of `x³ + y³ = 1`

Core Lean only, no Mathlib. `proofs/composite-19.md`, "## Law (183)", and `proofs/cubic.md`, "## Law (20)", which
is the case `m = n`, `n' = 1`. The lines are those of (19) at composite `n`: `β = m(j + kz)` with
`z = n'(x + ω)/m`, `m ≡ n' ≡ 1 (mod 6)` and `x ≡ 2 (mod 3)`. `G_a(𝔟) = Σ ζ_β^a/β̄` over `β ∈ 𝔟` prime to 3, with
`β ≡ ζ_β (mod 3)` a sixth root of unity, and `H = G_3 + 2G_5`. With `τ_R = (-b' + √-3)/2 = -c + ω`, the claims per
line are `X_u = (3^{5/4}n/4π) G_5(𝔟_u) = 3^{-1/4}(n/m) conj B(z/3)` and
`Y_u = (n/(4π 3^{1/4}))[H(𝔟_u) - H(𝔟_{-u})] = 3^{-3/4}(n/m) conj Θ₃(z₉/9)`.

* `zeta_class`, `zeta_neg`, `rotation`, `odd_powers`: `ζ_β` is the unit `≡ β (mod 3)`; `ζ_{-β} = -ζ_β` and
  `ζ_{ωβ} = ω ζ_β`, so `G_a(ω𝔟) = ω^{a+1} G_a(𝔟)`; and `ζ + ζ³ + ζ⁵` is `3` at `ζ = 1`, `-3` at `ζ = -1` and 0
  otherwise, so `F = (G_1 + G_3 + G_5)/6`.
* `line_class`: `β = mj + kn'(x + ω) ≡ (j + 2k) + kω (mod 3)`.
* `table3`, `expansion3`: Hecke's coefficient table `Σ_j ζ_{(j+2k)+kω} ω^{Mj} = √-3 χ(M + k)`, and
  `6 Σ_{km=N} χ(k + m)` is twice the coefficient of `B` for `N ≤ 200`.
* `kappa_table`, `expansion9`: at every `(m, n') mod 9`, `conj κ(m(j + kz₉))` as a function of `j mod 9` is
  `√-3 χ(k)(1 + 2[3 ∣ j] ω^{-kj/3})` for `3 ∤ k` and `√-3(ω^{-j} - ω^{-2j})` for `3 ∣ k`, the inverse of the
  Fourier table `3√-3 f(k, M)`; and `Σ_{km=N} f(k, m)` counts the `γ ∈ ℤ[3ω]` of norm `N` for `N ≤ 200`.
* `h_class`: on the line of `u`, `u(x + w₁²) ≡ x + w₁`, `w₁² + w₁ + 1 ≡ 0`, `b' ≡ 2w₁ + 1` and
  `h(u - 1) ≡ u + 1 (mod m)` give `hb' ≡ 2x - 1 (mod m)`.
* `norm_theta`, `norm_vartheta`, `class_theta`, `class_vartheta`: with `c² + c + 1 = nC`, `dτ_R - nt` has norm
  `n(Cd² + b'dt + nt²)` and `3dτ_R - nt` has norm `n(9Cd² + 3b'dt + nt²)`; both are `≡ -t (mod √-3)`, and the second
  is in `ℤ[3ω]`.
* `phase_theta`, `phase_vartheta`: the Poisson phases `(-1)^d e^{-πit/3} e^{πi hn'td/m}` and
  `(-1)^{d+t} e^{πi hn'td/m}` are `ω^t` times that of `conj e(N z/3)`, and exactly that of `conj e(N z₉/9)`.
* `models`: the hypotheses at every line of `n = 7`, 13, 91 and 133, by decide.

Hecke's limit and expansion, Poisson summation, the values `L(1, χ₋₃) = π/3√3` and `L(0, χ₋₃) = 1/3`, and Hecke's
root number stay hypotheses.
-/

namespace ThetaLaws.Fermat183

open ThetaLaws (ZW)
open ThetaLaws.Hex182 (wpow bTwice)

/-! ## Sixth roots and the rotation -/

/-- the sixth root of unity `≡ a + bω (mod 3)`, and 0 when `3 ∣ N(a + bω)` -/
def zeta (a b : Int) : ZW :=
  if a % 3 = 1 ∧ b % 3 = 0 then ⟨1, 0⟩ else if a % 3 = 0 ∧ b % 3 = 1 then ⟨0, 1⟩
  else if a % 3 = 2 ∧ b % 3 = 2 then ⟨-1, -1⟩ else if a % 3 = 2 ∧ b % 3 = 0 then ⟨-1, 0⟩
  else if a % 3 = 0 ∧ b % 3 = 2 then ⟨0, -1⟩ else if a % 3 = 1 ∧ b % 3 = 1 then ⟨1, 1⟩ else ⟨0, 0⟩

/-- **The class.** `ζ` is a unit, `≡ a + bω (mod 3)`, exactly when `3 ∤ a + b`, that is `3 ∤ N(a + bω)`. -/
theorem zeta_class : (List.range 3).all (fun a => (List.range 3).all fun b =>
    let a : Int := a
    let b : Int := b
    let z := zeta a b
    if (a + b) % 3 = 0 then z == ⟨0, 0⟩
    else ZW.norm z == 1 && (z.a - a) % 3 == 0 && (z.b - b) % 3 == 0) = true := by decide

/-- **Signs.** `ζ_{-β} = -ζ_β`, so the terms of `β` and `-β` cancel in `G_a` at even `a`. -/
theorem zeta_neg : (List.range 3).all (fun a => (List.range 3).all fun b =>
    let a : Int := a
    let b : Int := b
    zeta (-a) (-b) == -zeta a b) = true := by decide

/-- **Rotation.** `ωβ = -b + (a - b)ω` has `ζ_{ωβ} = ω ζ_β`. With `conj(ωβ) = ω² β̄`, the term `ζ^a/β̄` of
`G_a(ω𝔟)` is `ω^{a+1}` times that of `G_a(𝔟)`. -/
theorem rotation : (List.range 3).all (fun a => (List.range 3).all fun b =>
    let a : Int := a
    let b : Int := b
    zeta (-b) (a - b) == ZW.w * zeta a b) = true := by decide

/-- **Odd powers.** `ζ + ζ³ + ζ⁵` is `3` at `ζ = 1`, `-3` at `ζ = -1`, and 0 at the four other units. -/
theorem odd_powers : (List.range 3).all (fun a => (List.range 3).all fun b =>
    let a : Int := a
    let b : Int := b
    let z := zeta a b
    (a + b) % 3 == 0 ||
      z + z * z * z + z * z * z * z * z ==
        (if z == ⟨1, 0⟩ then ⟨3, 0⟩ else if z == ⟨-1, 0⟩ then ⟨-3, 0⟩ else ⟨0, 0⟩)) = true := by decide

/-- **Lines mod 3.** With `m ≡ n' ≡ 1` and `x ≡ 2 (mod 3)`, `β = (mj + kn'x) + kn'ω` is
`≡ (j + 2k) + kω (mod 3)`. -/
theorem line_class {m n1 x j k : Int} (hm : m % 3 = 1) (hn : n1 % 3 = 1) (hx : x % 3 = 2) :
    (m * j + k * n1 * x) % 3 = (j + 2 * k) % 3 ∧ (k * n1) % 3 = k % 3 := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 3 * M + 1 := ⟨m / 3, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n1 = 3 * N + 1 := ⟨n1 / 3, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, x = 3 * X + 2 := ⟨x / 3, by omega⟩
  have e1 : (3 * M + 1) * j + k * (3 * N + 1) * (3 * X + 2) =
      j + 2 * k + 3 * (M * j + 3 * k * N * X + 2 * k * N + k * X) := by grind
  have e2 : k * (3 * N + 1) = k + 3 * (k * N) := by grind
  rw [e1, e2]
  omega

/-! ## The expansion of `G_5` -/

/-- `χ₋₃(n) = (n/3)` -/
def chi (n : Int) : Int := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- **Hecke's table for `G_5`.** `Σ_{j mod 3} ζ_{(j+2k)+kω} ω^{Mj} = √-3 χ(M + k)`, with `√-3 = 1 + 2ω`. -/
theorem table3 : (List.range 3).all (fun k => (List.range 3).all fun M =>
    let k : Int := k
    let M : Int := M
    [0, 1, 2].foldl (fun acc (j : Int) => acc + zeta (j + 2 * k) k * wpow (M * j)) (⟨0, 0⟩ : ZW) ==
      chi (M + k) • (⟨1, 2⟩ : ZW)) = true := by decide

/-- `Σ_{km = N} g(k, m)` -/
def dsum (g : Int → Int → Int) (N : Nat) : Int :=
  (List.range (N + 1)).foldl (fun acc k => if k ≠ 0 ∧ N % k = 0 then acc + g k (N / k) else acc) 0

/-- **The coefficients of `B`.** For `1 ≤ N ≤ 200`, `6 Σ_{km=N} χ(k + m)` is twice the coefficient of `B` at `N`,
`-6r(N)` for `3 ∤ N` and `12r(N/3)` for `3 ∣ N`. -/
theorem expansion3 : (List.range 200).all (fun N =>
    6 * dsum (fun k m => chi (k + m)) (N + 1) == bTwice false (N + 1)) = true := by decide +kernel

/-! ## The expansion of `H(𝔟_u) - H(𝔟_{-u})` -/

/-- `κ(β)` at `β = a + bω`: `ζ³ + 2ζ⁵` at `ζ = ζ_β` if `3 ∤ Nβ`, `√-3 (ζ³ + 2ζ⁵)` at `ζ = ζ_{β/√-3}` if
`√-3 ∥ β`, and 0 if `3 ∣ β`; `β/√-3 = ((2b - a) + (b - 2a)ω)/3` -/
def kappa (a b : Int) : ZW :=
  let f := fun (z : ZW) => z * z * z + (2 : Int) • (z * z * z * z * z)
  if (a + b) % 3 ≠ 0 then f (zeta a b)
  else
    let a' := (2 * b - a) / 3
    let b' := (b - 2 * a) / 3
    if (a' + b') % 3 = 0 then ⟨0, 0⟩ else (⟨1, 2⟩ : ZW) * f (zeta a' b')

/-- the claimed `conj κ(m(j + kz₉))` at `j mod 9`: the inverse Fourier transform of `3√-3 f(k, M)` -/
def kform (k j : Int) : ZW :=
  if k % 3 ≠ 0 then
    chi k • ((⟨1, 2⟩ : ZW) * ((⟨1, 0⟩ : ZW) + (if j % 3 = 0 then (2 : Int) • wpow (-(k * (j / 3))) else ⟨0, 0⟩)))
  else (⟨1, 2⟩ : ZW) * (wpow (-j) - wpow (-2 * j))

/-- **The table at every class mod 9.** For `m, n' ≡ 1, 4, 7 (mod 9)` and `x₉ ≡ 5 (mod 9)`,
`β = mj + kn'x₉ + kn'ω` has `conj κ(β) = kform(k, j)` for `j, k mod 9`. Inverting over `j`, the Fourier
coefficients are `3√-3 f(k, M)` with `f = χ(k)(3[9 ∣ M] + 2[M ≡ k (mod 3)])` for `3 ∤ k` and
`f = 3χ(M/3)[3 ∥ M]` for `3 ∣ k`. -/
theorem kappa_table : [1, 4, 7].all (fun m => [1, 4, 7].all fun n1 =>
    (List.range 9).all fun k => (List.range 9).all fun j =>
      let k : Int := k
      let j : Int := j
      ZW.conj (kappa (m * j + k * n1 * 5) (k * n1)) == kform k j) = true := by decide +kernel

/-- `f(k, m)` of the table, at `k, m mod 9` -/
def ftab (k m : Int) : Int :=
  if k % 3 ≠ 0 then chi k * (3 * (if m % 9 = 0 then 1 else 0) + 2 * (if m % 3 = k % 3 then 1 else 0))
  else if m % 3 = 0 ∧ m % 9 ≠ 0 then 3 * chi (m / 3) else 0

/-- the number of `γ = a + bω ∈ ℤ[3ω]`, that is `3 ∣ b`, of norm `N`, for `N ≤ 216` -/
def r3 (N : Nat) : Int :=
  (List.range 35).foldl (fun acc (a : Nat) => (List.range 35).foldl (fun acc (b : Nat) =>
    let a : Int := a - 17
    let b : Int := b - 17
    if a * a - a * b + b * b = N ∧ b % 3 = 0 then acc + 1 else acc) acc) 0

/-- **The coefficients of `Θ₃`.** For `1 ≤ N ≤ 200`, `Σ_{km=N} f(k, m)` is the number of `γ ∈ ℤ[3ω]` of norm
`N`. -/
theorem expansion9 : (List.range 200).all (fun N => dsum ftab (N + 1) == r3 (N + 1)) = true := by
  decide +kernel

/-! ## The Poisson step -/

/-- **The class of `h`.** On the line of `u`, with `W = w₁`, all mod `m`: `u(x + W²) ≡ x + W`, `W² + W + 1 ≡ 0`,
`b' ≡ 2W + 1` and `h(u - 1) ≡ u + 1` give `hb' ≡ 2x - 1`. -/
theorem h_class {m u x W b h A B2 B3 A4 : Int} (h1 : u * (x + W * W) - (x + W) = m * A)
    (h2 : W * W + W + 1 = m * B2) (h3 : b - 2 * W - 1 = m * B3) (h4 : h * (u - 1) - (u + 1) = m * A4) :
    h * b - (2 * x - 1) = m * (h * B3 + h * B2 - h * A + A4 * (x + W * W) + A + B2) := by
  have key : h * b - (2 * x - 1) = h * (b - 2 * W - 1) + h * (W * W + W + 1) - h * (u * (x + W * W) - (x + W)) +
      (h * (u - 1) - (u + 1)) * (x + W * W) + (u * (x + W * W) - (x + W)) + (W * W + W + 1) := by grind
  rw [key, h1, h2, h3, h4]
  grind

/-- **Norms.** With `b' = 2c + 1` and `c² + c + 1 = nC`, `dτ_R - nt = (-cd - nt) + dω` has norm
`n(Cd² + b'dt + nt²)`. -/
theorem norm_theta {c d t n C : Int} (hC : c * c + c + 1 = n * C) :
    ZW.norm ⟨-c * d - n * t, d⟩ = n * (C * d * d + (2 * c + 1) * d * t + n * t * t) := by
  unfold ZW.norm
  dsimp only
  have key : (-c * d - n * t) * (-c * d - n * t) - (-c * d - n * t) * d + d * d -
      n * (C * d * d + (2 * c + 1) * d * t + n * t * t) = d * d * (c * c + c + 1 - n * C) := by grind
  rw [hC, Int.sub_self, Int.mul_zero] at key
  omega

/-- and `3dτ_R - nt` has norm `n(9Cd² + 3b'dt + nt²)` -/
theorem norm_vartheta {c d t n C : Int} (hC : c * c + c + 1 = n * C) :
    ZW.norm ⟨-3 * c * d - n * t, 3 * d⟩ = n * (9 * C * d * d + 3 * (2 * c + 1) * d * t + n * t * t) := by
  unfold ZW.norm
  dsimp only
  have key : (-3 * c * d - n * t) * (-3 * c * d - n * t) - (-3 * c * d - n * t) * (3 * d) + 3 * d * (3 * d) -
      n * (9 * C * d * d + 3 * (2 * c + 1) * d * t + n * t * t) = 9 * d * d * (c * c + c + 1 - n * C) := by grind
  rw [hC, Int.sub_self, Int.mul_zero] at key
  omega

/-- **Classes.** With `3 ∣ b'`, that is `c ≡ 1 (mod 3)`, and `n ≡ 1 (mod 3)`, `dτ_R - nt ≡ -t (mod √-3)`: the
sum of its coordinates is `≡ -t (mod 3)`. -/
theorem class_theta {c d t n : Int} (hc : c % 3 = 1) (hn : n % 3 = 1) : ((-c * d - n * t) + d) % 3 = (-t) % 3 := by
  obtain ⟨C, rfl⟩ : ∃ C, c = 3 * C + 1 := ⟨c / 3, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = 3 * N + 1 := ⟨n / 3, by omega⟩
  have e : (-(3 * C + 1) * d - (3 * N + 1) * t) + d = -t - 3 * (C * d + N * t) := by grind
  rw [e]
  omega

/-- and `3dτ_R - nt ≡ -t (mod 3)`, so it lies in `ℤ[3ω]` and is `≡ -t (mod √-3)` -/
theorem class_vartheta {c d t n : Int} (hn : n % 3 = 1) :
    (-3 * c * d - n * t) % 3 = (-t) % 3 ∧ (3 * d) % 3 = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = 3 * N + 1 := ⟨n / 3, by omega⟩
  have e : -3 * c * d - (3 * N + 1) * t = -t - 3 * (c * d + N * t) := by grind
  rw [e]
  omega

/-- `d² ≡ d (mod 2)` -/
theorem sq_mod2 (d : Int) : (d * d) % 2 = d % 2 := by
  rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with h | h
  · obtain ⟨g, rfl⟩ : ∃ g, d = 2 * g := ⟨d / 2, by omega⟩
    have e : 2 * g * (2 * g) = 2 * (2 * g * g) := by grind
    rw [e]; omega
  · obtain ⟨g, rfl⟩ : ∃ g, d = 2 * g + 1 := ⟨d / 2, by omega⟩
    have e : (2 * g + 1) * (2 * g + 1) = 2 * (2 * g * g + 2 * g) + 1 := by grind
    rw [e]; omega

/-- an odd factor keeps the class mod 2 -/
theorem odd_mul_mod2 {k y : Int} (hk : k % 2 = 1) : (k * y) % 2 = y % 2 := by
  obtain ⟨g, rfl⟩ : ∃ g, k = 2 * g + 1 := ⟨k / 2, by omega⟩
  have e : (2 * g + 1) * y = 2 * (g * y) + y := by grind
  rw [e]; omega

/-- with `b'` odd and `b'² + 3 = 4nC`, `nC` is odd -/
theorem c_odd {b n C : Int} (hb : b % 2 = 1) (hC : b * b + 3 = 4 * n * C) : (n * C) % 2 = 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c + 1 := ⟨b / 2, by omega⟩
  have e : (2 * c + 1) * (2 * c + 1) + 3 = 4 * (c * c + c + 1) := by grind
  have e2 : 4 * n * C = 4 * (n * C) := by grind
  rw [e, e2] at hC
  have := sq_mod2 c
  omega

/-- the parities on a line: `C = mD` and `D` are odd, and `H` is even -/
theorem parities {m n1 h b x C D H : Int} (hC : b * b + 3 = 4 * (m * n1) * C) (hD : C = m * D)
    (hH : h * b - (2 * x - 1) = m * H) (hm : m % 2 = 1) (hn : n1 % 2 = 1) (hh : h % 2 = 1) (hb : b % 2 = 1) :
    D % 2 = 1 ∧ H % 2 = 0 := by
  have h1 := c_odd hb hC
  have h2 : ((m * n1) * C) % 2 = C % 2 := odd_mul_mod2 (by have := odd_mul_mod2 (y := n1) hm; omega)
  have h3 : (m * D) % 2 = D % 2 := odd_mul_mod2 hm
  have h4 : (h * b) % 2 = b % 2 := odd_mul_mod2 hh
  have h5 : (m * H) % 2 = H % 2 := odd_mul_mod2 hm
  subst hD
  omega

/-- **The phase of `θ`.** With `n = mn'`, `b'² + 3 = 4nC`, `C = mD`, `hb' - (2x - 1) = mH`, `x ≡ 2 (mod 3)`,
`m ≡ 1 (mod 6)` and `n', h, b'` odd, `6m` divides `3md - 3mt + 3hn'td - n'(1 - 2x)N` for
`N = Cd² + b'dt + nt²`. So `(-1)^d e^{-πit/3} e^{πi hn'td/m}` is `ω^t e^{πi n'(1 - 2x)N/3m}`. -/
theorem phase_theta {m n1 h b x C D d t H : Int} (hC : b * b + 3 = 4 * (m * n1) * C) (hD : C = m * D)
    (hH : h * b - (2 * x - 1) = m * H) (hx : x % 3 = 2) (hm : m % 6 = 1) (hn : n1 % 2 = 1) (hh : h % 2 = 1)
    (hb : b % 2 = 1) :
    (3 * m * d - 3 * m * t + 3 * h * n1 * t * d - n1 * (1 - 2 * x) * (C * d * d + b * d * t + m * n1 * t * t)) %
      (6 * m) = 0 := by
  obtain ⟨hDo, hHe⟩ := parities hC hD hH (by omega) hn hh hb
  obtain ⟨H2, rfl⟩ : ∃ H2, H = 2 * H2 := ⟨H / 2, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, x = 3 * X + 2 := ⟨x / 3, by omega⟩
  subst hD
  have EC : b * b + 3 - 4 * (m * n1) * (m * D) = 0 := by omega
  have EH : h * b - (2 * (3 * X + 2) - 1) - m * (2 * H2) = 0 := by omega
  -- P = mR + n'hdt·EC - n'b'dt·EH, and P = 3S
  have key : 3 * m * d - 3 * m * t + 3 * h * n1 * t * d -
      n1 * (1 - 2 * (3 * X + 2)) * (m * D * d * d + b * d * t + m * n1 * t * t) =
      m * (3 * d - 3 * t + 2 * (2 * m * n1 * n1 * h * D * (d * t) - n1 * H2 * b * (d * t)) +
        n1 * (6 * X + 3) * (D * (d * d) + n1 * (t * t))) +
      n1 * h * d * t * (b * b + 3 - 4 * (m * n1) * (m * D)) -
      n1 * b * d * t * (h * b - (2 * (3 * X + 2) - 1) - m * (2 * H2)) := by grind
  have key3 : 3 * m * d - 3 * m * t + 3 * h * n1 * t * d -
      n1 * (1 - 2 * (3 * X + 2)) * (m * D * d * d + b * d * t + m * n1 * t * t) =
      3 * (m * d - m * t + h * n1 * t * d + n1 * (2 * X + 1) * (m * D * d * d + b * d * t + m * n1 * t * t)) := by
    grind
  rw [EC, EH, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.sub_zero] at key
  rw [key]
  generalize hR : 3 * d - 3 * t + 2 * (2 * m * n1 * n1 * h * D * (d * t) - n1 * H2 * b * (d * t)) +
      n1 * (6 * X + 3) * (D * (d * d) + n1 * (t * t)) = R at key
  generalize m * d - m * t + h * n1 * t * d + n1 * (2 * X + 1) * (m * D * d * d + b * d * t + m * n1 * t * t) = S
    at key3
  have h3R : R % 3 = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, m = 6 * a + 1 := ⟨m / 6, by omega⟩
    have e : m * R = 6 * (a * R) + R := by rw [ha]; grind
    omega
  have h2R : R % 2 = 0 := by
    have k1 : ((n1 * (6 * X + 3)) * (D * (d * d) + n1 * (t * t))) % 2 = (D * (d * d) + n1 * (t * t)) % 2 :=
      odd_mul_mod2 (by have := odd_mul_mod2 (y := 6 * X + 3) hn; omega)
    have k2 : (D * (d * d)) % 2 = (d * d) % 2 := odd_mul_mod2 hDo
    have k3 : (n1 * (t * t)) % 2 = (t * t) % 2 := odd_mul_mod2 hn
    have k4 := sq_mod2 d
    have k5 := sq_mod2 t
    have e : n1 * (6 * X + 3) * (D * (d * d) + n1 * (t * t)) =
        (n1 * (6 * X + 3)) * (D * (d * d) + n1 * (t * t)) := rfl
    omega
  obtain ⟨R6, rfl⟩ : ∃ R6, R = 6 * R6 := ⟨R / 6, by omega⟩
  exact Int.emod_eq_zero_of_dvd ⟨R6, by grind⟩

/-- **The phase of `ϑ`.** With the same line and `x₉ = 9X + 5 ≡ x (mod m)`, so `hb' - (2x₉ - 1) = mH`, `2m` divides
`m(d + t) + hn'td + n'(2X + 1)N` for `N = 9Cd² + 3b'dt + nt²`. So `(-1)^{d+t} e^{πi hn'td/m}` is
`e^{πi n'(1 - 2x₉)N/9m}`, the phase of `conj e(N z₉/9)`. -/
theorem phase_vartheta {m n1 h b X C D d t H : Int} (hC : b * b + 3 = 4 * (m * n1) * C) (hD : C = m * D)
    (hH : h * b - (2 * (9 * X + 5) - 1) = m * H) (hm : m % 6 = 1) (hn : n1 % 2 = 1) (hh : h % 2 = 1)
    (hb : b % 2 = 1) :
    (m * (d + t) + h * n1 * t * d + n1 * (2 * X + 1) * (9 * C * d * d + 3 * b * d * t + m * n1 * t * t)) %
      (2 * m) = 0 := by
  obtain ⟨hDo, hHe⟩ := parities hC hD hH (by omega) hn hh hb
  subst hD
  have EC : b * b + 3 - 4 * (m * n1) * (m * D) = 0 := by omega
  have EH : h * b - (2 * (9 * X + 5) - 1) - m * H = 0 := by omega
  -- 3Q = mR + n'hdt·EC - n'b'dt·EH
  have key : 3 * (m * (d + t) + h * n1 * t * d +
      n1 * (2 * X + 1) * (9 * (m * D) * d * d + 3 * b * d * t + m * n1 * t * t)) =
      m * (3 * (d + t) + 4 * m * n1 * n1 * h * D * d * t - n1 * H * b * d * t +
        3 * n1 * (2 * X + 1) * (9 * D * d * d + n1 * t * t)) +
      n1 * h * d * t * (b * b + 3 - 4 * (m * n1) * (m * D)) -
      n1 * b * d * t * (h * b - (2 * (9 * X + 5) - 1) - m * H) := by grind
  rw [EC, EH, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.sub_zero] at key
  have hQ2 : (m * (d + t) + h * n1 * t * d +
      n1 * (2 * X + 1) * (9 * (m * D) * d * d + 3 * b * d * t + m * n1 * t * t)) % 2 = 0 := by
    have e : m * (d + t) + h * n1 * t * d + n1 * (2 * X + 1) * (9 * (m * D) * d * d + 3 * b * d * t + m * n1 * t * t) =
        m * (d + t) + (h * n1) * (d * t) +
          (n1 * (2 * X + 1)) * ((9 * (m * D)) * (d * d) + (3 * b) * (d * t) + (m * n1) * (t * t)) := by grind
    rw [e]
    have o1 : (h * n1) % 2 = 1 := by have := odd_mul_mod2 (y := n1) hh; omega
    have o2 : (n1 * (2 * X + 1)) % 2 = 1 := by have := odd_mul_mod2 (y := 2 * X + 1) hn; omega
    have o3 : (9 * (m * D)) % 2 = 1 := by have := odd_mul_mod2 (y := D) (show m % 2 = 1 by omega); omega
    have o4 : (3 * b) % 2 = 1 := by omega
    have o5 : (m * n1) % 2 = 1 := by have := odd_mul_mod2 (y := n1) (show m % 2 = 1 by omega); omega
    have k0 := odd_mul_mod2 (y := d + t) (show m % 2 = 1 by omega)
    have k1 := odd_mul_mod2 (y := d * t) o1
    have k2 := odd_mul_mod2 (y := (9 * (m * D)) * (d * d) + (3 * b) * (d * t) + (m * n1) * (t * t)) o2
    have k3 := odd_mul_mod2 (y := d * d) o3
    have k4 := odd_mul_mod2 (y := d * t) o4
    have k5 := odd_mul_mod2 (y := t * t) o5
    have k6 := sq_mod2 d
    have k7 := sq_mod2 t
    omega
  generalize m * (d + t) + h * n1 * t * d +
      n1 * (2 * X + 1) * (9 * (m * D) * d * d + 3 * b * d * t + m * n1 * t * t) = Q at key hQ2 ⊢
  generalize 3 * (d + t) + 4 * m * n1 * n1 * h * D * d * t - n1 * H * b * d * t +
      3 * n1 * (2 * X + 1) * (9 * D * d * d + n1 * t * t) = R at key
  obtain ⟨a, ha⟩ : ∃ a, m = 6 * a + 1 := ⟨m / 6, by omega⟩
  have e : m * R = 6 * (a * R) + R := by rw [ha]; grind
  have hR : R = 3 * (Q - 2 * (a * R)) := by omega
  have hQ : Q = m * (Q - 2 * (a * R)) := by
    have : 3 * Q = 3 * (m * (Q - 2 * (a * R))) := by rw [key, hR]; grind
    omega
  generalize hK : Q - 2 * (a * R) = K at hQ
  have hm2 : (m * K) % 2 = K % 2 := odd_mul_mod2 (by omega)
  obtain ⟨K2, rfl⟩ : ∃ K2, K = 2 * K2 := ⟨K / 2, by omega⟩
  exact Int.emod_eq_zero_of_dvd ⟨K2, by rw [hQ]; grind⟩

/-! ## Models -/

/-- the line of `u`: `m = ∏ p` over `p ∣ n` with `u ≢ 1 (mod p)`, `x ≡ 2 (mod 3)` with `u(x + W²) ≡ x + W`,
`h` odd with `h(u - 1) ≡ u + 1`, and `x₉ ≡ 5 (mod 9)` with `x₉ ≡ x (mod m)`; then the hypotheses of the phases -/
def lineOk (n : Nat) (ps : List Nat) (b W u : Nat) : Bool :=
  let m := ps.foldl (fun acc p => if (u - 1) % p != 0 then acc * p else acc) 1
  let n1 := n / m
  let x := Hex181.first (3 * m) fun x => x % 3 == 2 && (((u : Int) * (x + W * W) - (x + W)) % m == 0)
  let h := Hex181.first (2 * m) fun h => h % 2 == 1 && (((h : Int) * ((u : Int) - 1) - (u + 1)) % m == 0)
  let x9 := Hex181.first (9 * m) fun y => y % 9 == 5 && (((y : Int) - x) % m == 0)
  m % 6 == 1 && n1 % 6 == 1 && m * n1 == n && x < 3 * m && h < 2 * m && x9 < 9 * m && x9 % 9 == 5 &&
    ((h : Int) * b - (2 * x - 1)) % m == 0 && ((h : Int) * b - (2 * x9 - 1)) % m == 0

/-- **Models.** At `n = 7`, 13, 91 and 133, with `w₁ ≡ ω (mod π₁)` and `b' ≡ 3 (mod 6)`, `b' ≡ 2w₂ + 1 (mod n²)`:
`n² ∣ (b'² + 3)/4`, `w₁² + w₁ + 1 ≡ 0` and `b' ≡ 2w₁ + 1 (mod n)`, and the hypotheses hold at every line. -/
theorem models : ([(7, [7], 159, 2), (13, [13], 969, 3), (91, [7, 13], 6039, 16), (133, [7, 19], 56901, 121)] :
    List (Nat × List Nat × Nat × Nat)).all (fun (n, ps, b, W) =>
      b % 6 == 3 && (b * b + 3) % (4 * n * n) == 0 && (W * W + W + 1) % n == 0 &&
        ((b : Int) - 2 * W - 1) % n == 0 &&
        (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n ps b W (u + 1)) = true := by
  decide +kernel

end ThetaLaws.Fermat183
