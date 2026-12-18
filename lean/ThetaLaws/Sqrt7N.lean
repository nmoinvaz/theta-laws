import ThetaLaws.Sqrt7

/-!
# Law (179): the `L` line of (176) at every conductor prime to 7

Core Lean only, no Mathlib. `proofs/sqrt-7-conductors.md`. Let `N` be prime to 7 with every odd prime split in
`K = ℚ(√-7)`, `b² ≡ -7 (mod 16N²)`, `τ = (b + √-7)/(8N²)` and `q` the kernel of `O_K → ℤ/N`, `√-7 ↦ b`. For
`u ∈ (ℤ/N)*` the line has `n' = gcd(u - 1, N)`, `m = N/n'`, `v = (u - 1)/n'`, and `A₀` with `7 ∣ A₀`,
`A₀ ≡ n' (mod 2)` and `A₀v + b(1 + u) ≡ 0 (mod 2m)`; `𝔟 = mℤ + (A₀ + n'√-7)/2 ℤ` and `z = (A₀ + n'√-7)/(2m)`.
Elements of `O_K` are `(a + c√-7)/2` with `a ≡ c (mod 2)`.

* `line_member`: `β = mj + k(A₀ + n'√-7)/2` has `a = 2mj + kA₀`, `c = kn'`, and
  `a(1 - u) - cb(1 + u) = -2N(jv + kR)`, the condition `β̄ ≡ uβ (mod q)`.
* `line_even`: at odd `m` the congruence mod `m` is one mod `2m`, as `A₀v + b(1 + u)` is even.
* `norm_two`, `ideal_closed`: with `b = 2r + 1`, `N(ω + r) = r² + r + 2 = 4N²c`, so `2Nℤ + (ω + r)ℤ`, which is
  `2Nℤ + β₀ℤ` with `β₀ = (b + √-7)/2`, is closed under `ω`: an ideal of norm `2N`.
* `Sqrt7.line_norm` at `n = N`: `(tb - 4Nν)² + 7t² = 8N N(γ)`, `N(γ) = 2Nct² - bνt + 2Nν²`.
* `phase_seven`, `phase_even`, `phase_odd`: from the line, `A₀b/7 ≡ 2w + n' (mod 2m)` with `vw ≡ 1`.
* `phase_odd_needs_even`: at odd `m` the step needs the parity of `X`.
* `line_phase`: then `2m ∣ ν(2l₀ + n't) + (A₀/7) N(γ)` at `l₀ ≡ tw (mod m)`, so the phase `e(νs₀/(2m))` of the
  Poisson step is that of `conj Θ(z/7)`.
* `Sqrt7.line_weight` at `n' = 1`, `x = A₀`: `ε(β) = (j/7)`.
* `models`, `members`: the recipe's hypotheses at every line of nine `N`, and the line set equal to the lattice over
  a period of `N O_K` at five.
* `old_shape`: at `N = 121`, `u = 12`, no `A₀` divisible by `n' = 11` meets the line: (176)'s lattice
  `mℤ + n'(x + √-7)/2 ℤ` needs `gcd(m, n') = 1`.

Hecke's limit, the Gauss sum's sign, Lipschitz's formula and the expansion (`Sqrt7`), Poisson summation, that `v`
is prime to `m`, the index count, and the cancellation of the `β` and `(k, l)` that share a prime with `N` by
primitivity stay hypotheses.
-/

namespace ThetaLaws.Sqrt7N

/-- **Membership.** With `N = mn'`, `u - 1 = n'v` and `A₀v + b(1 + u) = 2mR`, `β = mj + k(A₀ + n'√-7)/2` meets
`a(1 - u) - cb(1 + u) = -2N(jv + kR)` at `a = 2mj + kA₀`, `c = kn'`. -/
theorem line_member {N m n' u v b A₀ R j k : Int} (hN : N = m * n') (hv : u - 1 = n' * v)
    (hR : A₀ * v + b * (1 + u) = 2 * m * R) :
    (2 * m * j + k * A₀) * (1 - u) - k * n' * b * (1 + u) = -(2 * N) * (j * v + k * R) := by
  have hu : 1 - u = -(n' * v) := by omega
  have e : (2 * m * j + k * A₀) * (1 - u) - k * n' * b * (1 + u) =
      -(2 * (m * n')) * (j * v) - k * n' * (A₀ * v + b * (1 + u)) := by rw [hu]; grind
  rw [e, hR, hN]; grind

/-- **Odd `m`.** With `A₀ ≡ n'`, `b` odd and `u - 1 = n'v`, `A₀v + b(1 + u)` is even, so `m ∣` it gives `2m ∣` it. -/
theorem line_even {m n' u v b A₀ S : Int} (hv : u - 1 = n' * v) (hA : (A₀ - n') % 2 = 0) (hb : b % 2 = 1)
    (hm : m % 2 = 1) (hS : A₀ * v + b * (1 + u) = m * S) : (A₀ * v + b * (1 + u)) % (2 * m) = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, A₀ = n' + 2 * α := ⟨(A₀ - n') / 2, by omega⟩
  obtain ⟨β, hβ⟩ : ∃ β, b = 2 * β + 1 := ⟨b / 2, by omega⟩
  have hu : u = 1 + n' * v := by omega
  have ev : A₀ * v + b * (1 + u) = 2 * (n' * v + α * v + 2 * β + 1 + β * n' * v) := by rw [hα, hβ, hu]; grind
  have hS2 : (m * S) % 2 = 0 := by rw [← hS, ev]; omega
  have hs : S % 2 = 0 := by
    have := Int.mul_emod m S 2
    rw [hm, hS2] at this
    rcases (by omega : S % 2 = 0 ∨ S % 2 = 1) with h | h
    · exact h
    · rw [h] at this; omega
  obtain ⟨S', hS'⟩ : ∃ S', S = 2 * S' := ⟨S / 2, by omega⟩
  rw [hS, hS']
  have : m * (2 * S') = 2 * m * S' := by grind
  rw [this]; exact Int.mul_emod_right _ _

/-- **The norm of `ω + r`.** With `b = 2r + 1` and `b² + 7 = 16N²c`, `r² + r + 2 = 2N · 2Nc`. -/
theorem norm_two {N b c r : Int} (hb : b = 2 * r + 1) (hc : b * b + 7 = 16 * N * N * c) :
    r * r + r + 2 = 2 * N * (2 * N * c) := by
  have h4 : 4 * (r * r + r + 2) = 4 * (2 * N * (2 * N * c)) := by
    have : 4 * (r * r + r + 2) = b * b + 7 := by rw [hb]; grind
    rw [this, hc]; grind
  exact Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) h4

/-- **An ideal.** `s + tω` lies in `2Nℤ + (ω + r)ℤ` when `2N ∣ s - rt`. With `ω² = ω - 2`, `ω(s + tω) =
-2t + (s + t)ω`, and `2N ∣ r² + r + 2` keeps it there. -/
theorem ideal_closed {N r s t : Int} (hl : (s - r * t) % (2 * N) = 0) (hr : (r * r + r + 2) % (2 * N) = 0) :
    (-2 * t - r * (s + t)) % (2 * N) = 0 := by
  obtain ⟨X, hX⟩ : ∃ X, s - r * t = 2 * N * X := ⟨(s - r * t) / (2 * N), (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hl)).symm⟩
  obtain ⟨Y, hY⟩ : ∃ Y, r * r + r + 2 = 2 * N * Y :=
    ⟨(r * r + r + 2) / (2 * N), (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hr)).symm⟩
  have e : -2 * t - r * (s + t) = 2 * N * (-(r * X) - t * Y) := by
    have : -2 * t - r * (s + t) = -(r * (s - r * t)) - t * (r * r + r + 2) := by grind
    rw [this, hX, hY]; grind
  rw [e]; exact Int.mul_emod_right _ _

/-- **Seven times the phase.** From `N = mn'`, `u - 1 = n'v`, `vw = 1 + mT`, `A₀ = 7A₀'`, `A₀v + b(1 + u) = 2mR`
and `b² + 7 = 16N²c`, `7v(A₀'b - 2w - n') = 2m(Rb - 8n'Nc(1 + u) - 7T)`. -/
theorem phase_seven {N m n' u v w b c A₀ A₀' R T : Int} (hN : N = m * n') (hv : u - 1 = n' * v)
    (hw : v * w = 1 + m * T) (hA : A₀ = 7 * A₀') (hR : A₀ * v + b * (1 + u) = 2 * m * R)
    (hc : b * b + 7 = 16 * N * N * c) :
    7 * v * (A₀' * b - 2 * w - n') = 2 * m * (R * b - 8 * n' * N * c * (1 + u) - 7 * T) := by
  have h1 : 7 * v * (A₀' * b) = b * (A₀ * v) := by rw [hA]; grind
  have h2 : A₀ * v = 2 * m * R - b * (1 + u) := by omega
  have h3 : b * (2 * m * R - b * (1 + u)) = 2 * m * R * b - (b * b + 7) * (1 + u) + 7 * (1 + u) := by grind
  have h4 : 7 * v * (A₀' * b - 2 * w - n') = 7 * v * (A₀' * b) - 14 * (v * w) - 7 * (n' * v) := by grind
  rw [h4, h1, h2, h3, hc, hw, ← hv, hN]; grind

/-- **Even `m`.** With `vw = 1 + 2mT` and `7g = 1 + 2mG`, `2m ∣ 7vX` gives `2m ∣ X`. -/
theorem phase_even {m v w g G T X Y : Int} (hw : v * w = 1 + 2 * m * T) (hg : 7 * g = 1 + 2 * m * G)
    (hX : 7 * v * X = 2 * m * Y) : X % (2 * m) = 0 := by
  have e : X = 2 * m * (g * w * Y - X * (G + T + 2 * m * G * T)) := by
    have : X = X * (7 * g) * (v * w) - 2 * m * (X * (G + T + 2 * m * G * T)) := by rw [hg, hw]; grind
    rw [this]
    have : X * (7 * g) * (v * w) = g * w * (7 * v * X) := by grind
    rw [this, hX]; grind
  rw [e]; exact Int.mul_emod_right _ _

/-- **Odd `m`.** With `vw = 1 + mT`, `7g = 1 + mG`, `2m ∣ 7vX` and `X` even, `2m ∣ X`. -/
theorem phase_odd {m v w g G T X Y : Int} (hm : m % 2 = 1) (hw : v * w = 1 + m * T) (hg : 7 * g = 1 + m * G)
    (hX : 7 * v * X = 2 * m * Y) (h2 : X % 2 = 0) : X % (2 * m) = 0 := by
  have e : X = m * (2 * g * w * Y - X * (G + T + m * G * T)) := by
    have : X = X * (7 * g) * (v * w) - m * (X * (G + T + m * G * T)) := by rw [hg, hw]; grind
    rw [this]
    have : X * (7 * g) * (v * w) = g * w * (7 * v * X) := by grind
    rw [this, hX]; grind
  generalize hZ : 2 * g * w * Y - X * (G + T + m * G * T) = Z at e
  have hZ2 : Z % 2 = 0 := by
    have := Int.mul_emod m Z 2
    rw [hm, ← e, h2] at this
    rcases (by omega : Z % 2 = 0 ∨ Z % 2 = 1) with h | h
    · exact h
    · rw [h] at this; omega
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z = 2 * Z' := ⟨Z / 2, by omega⟩
  rw [e, hZ']
  have : m * (2 * Z') = 2 * m * Z' := by grind
  rw [this]; exact Int.mul_emod_right _ _

/-- **`phase_odd` needs `X` even.** `m = 1`, `v = 2`, `w = 1`, `T = 1`, `g = 1`, `G = 6`, `X = 1`, `Y = 7` meet its
other hypotheses, and `2m ∤ X`. -/
theorem phase_odd_needs_even : ∃ m v w g G T X Y : Int, m % 2 = 1 ∧ v * w = 1 + m * T ∧ 7 * g = 1 + m * G ∧
    7 * v * X = 2 * m * Y ∧ X % (2 * m) ≠ 0 :=
  ⟨1, 2, 1, 1, 6, 1, 1, 7, by decide⟩

/-- **The phase.** With `N = mn'` and `A₀'b - 2w - n' = 2mR`, `2m ∣ ν(2l₀ + n't) + A₀' N(γ)` at `l₀ = tw + mK`,
`N(γ) = 2Nct² - bνt + 2Nν²`. -/
theorem line_phase {N m n' b c A₀' w t ν K R : Int} (hN : N = m * n') (hX : A₀' * b - 2 * w - n' = 2 * m * R) :
    (ν * (2 * (t * w + m * K) + n' * t) + A₀' * (2 * N * c * t * t - b * ν * t + 2 * N * ν * ν)) % (2 * m) = 0 := by
  have e : ν * (2 * (t * w + m * K) + n' * t) + A₀' * (2 * N * c * t * t - b * ν * t + 2 * N * ν * ν) =
      2 * m * (ν * K + n' * A₀' * (c * t * t + ν * ν)) - ν * t * (A₀' * b - 2 * w - n') := by rw [hN]; grind
  rw [e, hX]
  have : 2 * m * (ν * K + n' * A₀' * (c * t * t + ν * ν)) - ν * t * (2 * m * R) =
      2 * m * (ν * K + n' * A₀' * (c * t * t + ν * ν) - ν * t * R) := by grind
  rw [this]; exact Int.mul_emod_right _ _

/-! ## The recipe at every line of nine conductors -/

/-- the first `x < k` with `p x`, or `k` -/
def first (k : Nat) (p : Nat → Bool) : Nat := ((List.range k).find? p).getD k

/-- `n'`, `m`, `v`, `A₀` and `w ≡ v⁻¹` (mod `2m` at even `m`, mod `m` at odd `m`) of the line of `u` -/
def recipe (N b u : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let n' := Nat.gcd (u - 1) N
  let m := N / n'
  let v := (u - 1) / n'
  let M := if m % 2 = 0 then 2 * m else m
  let a := first (14 * m) fun a => a % 7 == 0 && a % 2 == n' % 2 && (a * v + b * (1 + u)) % M == 0
  let w := first M fun w => (v * w) % M == 1 % M
  (n', m, v, a, w)

/-- the hypotheses of `line_member`, `phase_even` or `phase_odd`, and `line_phase` at the line of `u` -/
def lineOk (N b u : Nat) : Bool :=
  let (n', m, v, a, w) := recipe N b u
  let M := if m % 2 = 0 then 2 * m else m
  n' * m == N && n' * v + 1 == u && a < 14 * m && Nat.gcd v m == 1 && (v * w) % M == 1 % M &&
    ((a / 7 : Int) * b - 2 * w - n') % (2 * m) == 0

/-- every unit `u` mod `N` -/
def allLines (N b : Nat) : Bool :=
  (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || lineOk N b (u + 1)

/-- `(N, b)` with `b² ≡ -7 (mod 16N²)` -/
def table : List (Nat × Nat) :=
  [(4, 203), (8, 843), (16, 3915), (32, 16203), (44, 22475), (88, 6987), (121, 68939), (176, 130891), (92, 40139)]

theorem table_roots : table.all (fun (N, b) => (b * b + 7) % (16 * N * N) == 0) = true := by decide

/-- **Models.** The recipe meets every hypothesis at every line of nine `N`, the 2-power ones included. -/
theorem models : table.all (fun (N, b) => allLines N b) = true := by decide +kernel

/-- the line set `{β : a(1 - u) ≡ cb(1 + u) (mod 2N)}` and the lattice agree over `0 ≤ a < 2N`, `0 ≤ c < N` -/
def membersOk (N b u : Nat) : Bool :=
  let (n', m, _, a₀, _) := recipe N b u
  (List.range (2 * N)).all fun a => (List.range N).all fun c =>
    (a + c) % 2 == 1 ||
      ((((a : Int) * (1 - u) - c * b * (1 + u)) % (2 * N) == 0) ==
        (c % n' == 0 && ((a : Int) - (c / n' : Nat) * a₀) % (2 * m) == 0))

/-- **Members.** The line set is the lattice at every line of five `N`. -/
theorem members : [(4, 203), (8, 843), (16, 3915), (32, 16203), (44, 22475)].all
    (fun (N, b) => (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || membersOk N b (u + 1)) = true := by
  decide +kernel

/-- **(176)'s shape fails.** At `N = 121`, `u = 12`: `n' = m = 11`, and no `A₀ = 11x` has
`A₀v + b(1 + u) ≡ 0 (mod 11)`, as `u ≡ 1` makes it `2b ≢ 0`. -/
theorem old_shape : recipe 121 68939 12 = (11, 11, 1, 7, 1) ∧
    (List.range 22).all (fun x => (11 * x * 1 + 68939 * 13) % 11 != 0) = true := by decide

end ThetaLaws.Sqrt7N
