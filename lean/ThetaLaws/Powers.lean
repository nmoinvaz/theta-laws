import ThetaLaws.Sqrt7N
import ThetaLaws.Inert2
import ThetaLaws.Gaussian
import ThetaLaws.Sqrt2
import ThetaLaws.Composite19
import ThetaLaws.Hex182
import ThetaLaws.Fermat183

/-!
# Law (180): the `L` lines of (19), (158), (177), (178), (181), (182) and (183) at every conductor built from split primes

Core Lean only, no Mathlib. `proofs/power-lines.md`. Let `N` be odd, prime to the discriminant, with every prime
split in `K`, `b² ≡ -D (mod N²)` and `q` the kernel of `O_K → ℤ/N`. For `u ∈ (ℤ/N)*` the line has
`n' = gcd(u - 1, N)`, `m = N/n'`, `v = (u - 1)/n'` and `vw ≡ 1 (mod m)`. With `θ = i`, `√-2` or `ω`, the lattice is
`mℤ + (A₀ + n'θ)ℤ` with `A₀v + B ≡ 0 (mod m)`, `B = b(1 + u)` or `uy - y²` with `y ≡ ω`; over the inert fields
of (177) it is `mℤ + (A₀ + n'√-d)/2 ℤ`, as in law (179). `A₀` takes the class of `n'x` in the squarefree proofs:
`d ∣ A₀` odd, `A₀` odd, `8 ∣ A₀`, or `A₀ ≡ 2 (mod 3)`. Where `gcd(m, n') = 1`, `A₀ = n'x`.

* `line_member`: `β = mj + k(A₀ + n'θ)` has `a(1 - u) - cB = -N(jv + kR)`, the condition `β̄ ≡ uβ (mod q)`.
  `Sqrt7N.line_member` is the same over the inert fields.
* `cancel`, `key177`, `key178`, `key158`, `key19`, `cong177`, `cong178`, `cong158`, `cong19`: from the line,
  `A₀'b ≡ 2w + n'` with `A₀ = dA₀'`, `A₀b ≡ 2w + n'`, `A₀b ≡ 2(2w + n')`, and `(n' - 2A₀)b ≡ -3(2w + n')`
  (mod `m`). These replace `x'b + h ≡ 0`, `xb + h ≡ 0`, `xb + 2h ≡ 0` and `3h ≡ (1 - 2x)b` of the squarefree
  proofs, with `-(2w + n')` for `hn'`, which needs `1 - u` prime to `m`.
* `phase177`, `phase178_odd`, `phase178_even`, `phase178_plain`, `pm178`, `phase158`, `phase19`: the phases of the
  Poisson steps, from `Inert2.line_phase`, `Gaussian.phase_odd`, `phase_even`, `phase_plain`, `pm_phase`,
  `Sqrt2.line_phase` at `n' = 1`, `x = A₀`, `h = -(2w + n')`, and from `poisson_phase_comp` at `h = -(2w + n')`,
  `1 - 2x = n' - 2A₀`. The terms in `N` differ from those in `m` by `A₀ m(n' - 1)(...)`, a multiple of `2m`, or
  of `8m` at `8 ∣ A₀`.
* `primary_gen`: `mj + k(A₀ + n'i)` is primary exactly at `k = 2k₁`, `j ≡ 1 (mod 4)`.
* `primary181`, `phase181`: `(mj + kA₀) + kn'ω` is primary exactly at `k` even and `j ≡ 1 (mod 6)`, and the phase
  of the Poisson step of (181) at `τ/2`, from `Hex181.phase` at `n' = 1`, `x = A₀ - (n' - 1)/2`,
  `h = -(2w + n')`, with the congruence of `cong19`. The terms in `N` differ from those in `m` by
  `(2A₀ - n')m(n' - 1)(ct² + M²)`, a multiple of `6m`.
* `cube182`, `phase182`, `roots182`: on `(mj + kA₀) + kn'ω`, `j(β) ≡ k (mod 3)` at `j ≡ 1 (mod 3)`, and the phase
  of the Poisson step of (182) at `τ'`, from `Hex182.phase` at `n' = 1`, `x = A₀ - (n' - 1)/2`,
  `h = -(2w + n')` and `b₃ = 3ℓ ≡ b (mod m)`, with the congruence of `cong19` divided by 3. The terms in `N` differ
  from those in `m` by `12m j((2A₀ - n')2Ct² + 3(A₀ - 3j - 1)M²)` with `n' = 6j + 1`. `roots182` gives `b₃` at
  the `N` of `t19`.
* `class183`, `line183`, `class9_183`, `phase183`, `phase183v`, `models183`: the lines of (183) are those of (19) with
  `y = W²`, `W ≡ w₁`. On them `(2w + n')b' ≡ 2A₀ - n' (mod m)`, `β ≡ (j + 2k) + kω (mod 3)`, and the phases of the
  Poisson steps are `Fermat183.phase_theta` and `phase_vartheta` at `h = 2w + n'`, `K = 2A₀ - n'` and
  `9K = 2A₉ - n'`, with `A₉ ≡ A₀ (mod m)` and `A₉ ≡ 5n' (mod 9)`. `class9_183` puts each line in a class of
  `Fermat183.kappa_table`. `models183` checks the hypotheses at every line of `N = 49`, 169 and 343.
* `shape_fails`: where a prime `p` divides `m` and `A₀`, it divides `B`. As `B ≢ 0 (mod p)` at `u ≡ 1 (mod p)`,
  the squarefree lattice `mℤ + n'(x + θ)ℤ` fails where `p ∣ gcd(m, n')`.
* `models`, `members`, `old_shapes`: the recipe's hypotheses at every line of 19 `(N, b)`, the line set equal to the
  lattice over a period of `N O_K` at five, and the squarefree lattice failing at `N = 25, 9, 49`.

Hecke's limit, the expansions, Poisson summation, the ideals `NZ + β₀Z` and their norms (as in the squarefree
files with `N` for `n`), that `v` is prime to `m`, the index count, and the cancellation of the `β` and `(k, l)`
that share a prime with `N` by primitivity stay hypotheses.
-/

namespace ThetaLaws.Powers

/-- **Membership.** With `N = mn'`, `u - 1 = n'v` and `A₀v + B = mR`, `β = mj + k(A₀ + n'θ)` meets
`a(1 - u) ≡ cB (mod N)`. -/
theorem line_member {N m n' u v B A₀ R j k : Int} (hN : N = m * n') (hv : u - 1 = n' * v)
    (hR : A₀ * v + B = m * R) :
    (m * j + k * A₀) * (1 - u) - k * n' * B = -N * (j * v + k * R) := by
  have hu : u = 1 + n' * v := by omega
  have hB : B = m * R - A₀ * v := by omega
  subst hu hN hB
  grind

/-- **Cancelling a unit.** With `vw = 1 + mT`, `vX = mY` gives `X = m(wY - TX)`. -/
theorem cancel {m v w T X Y : Int} (hw : v * w = 1 + m * T) (h : v * X = m * Y) :
    X = m * (w * Y - T * X) := by
  have e1 : X * (v * w) - m * T * X = X := by rw [hw]; grind
  calc X = X * (v * w) - m * T * X := e1.symm
    _ = w * (v * X) - m * T * X := by grind
    _ = w * (m * Y) - m * T * X := by rw [h]
    _ = m * (w * Y - T * X) := by grind

/-- **(177).** With `A₀v + b(1 + u) = mR`, `A₀ = dA₀'`, `b² + d = mC` and `vw = 1 + mT`,
`dv(A₀'b - 2w - n') = m(bR - C(1 + u) - 2dT)`. -/
theorem key177 {d m n' u v w b C A₀' R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T)
    (hR : d * A₀' * v + b * (1 + u) = m * R) (hC : b * b + d = m * C) :
    d * (v * (A₀' * b - 2 * w - n')) = m * (b * R - C * (1 + u) - 2 * d * T) := by
  have hu : u = 1 + n' * v := by omega
  subst hu
  have E1 : d * A₀' * v + b * (1 + (1 + n' * v)) - m * R = 0 := by omega
  have E2 : v * w - 1 - m * T = 0 := by omega
  have E3 : b * b + d - m * C = 0 := by omega
  have key : d * (v * (A₀' * b - 2 * w - n')) - m * (b * R - C * (1 + (1 + n' * v)) - 2 * d * T) =
      b * (d * A₀' * v + b * (1 + (1 + n' * v)) - m * R) - 2 * d * (v * w - 1 - m * T) -
        (1 + (1 + n' * v)) * (b * b + d - m * C) := by grind
  rw [E1, E2, E3] at key
  omega

/-- **(178).** With `A₀v + b(1 + u) = mR`, `b² + 1 = mC` and `vw = 1 + mT`,
`v(A₀b - 2w - n') = m(bR - C(1 + u) - 2T)`. -/
theorem key178 {m n' u v w b C A₀ R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T)
    (hR : A₀ * v + b * (1 + u) = m * R) (hC : b * b + 1 = m * C) :
    v * (A₀ * b - 2 * w - n') = m * (b * R - C * (1 + u) - 2 * T) := by
  have hu : u = 1 + n' * v := by omega
  subst hu
  have E1 : A₀ * v + b * (1 + (1 + n' * v)) - m * R = 0 := by omega
  have E2 : v * w - 1 - m * T = 0 := by omega
  have E3 : b * b + 1 - m * C = 0 := by omega
  have key : v * (A₀ * b - 2 * w - n') - m * (b * R - C * (1 + (1 + n' * v)) - 2 * T) =
      b * (A₀ * v + b * (1 + (1 + n' * v)) - m * R) - 2 * (v * w - 1 - m * T) -
        (1 + (1 + n' * v)) * (b * b + 1 - m * C) := by grind
  rw [E1, E2, E3] at key
  omega

/-- **(158).** With `A₀v + b(1 + u) = mR`, `b² + 2 = mC` and `vw = 1 + mT`,
`v(A₀b - 2(2w + n')) = m(bR - C(1 + u) - 4T)`. -/
theorem key158 {m n' u v w b C A₀ R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T)
    (hR : A₀ * v + b * (1 + u) = m * R) (hC : b * b + 2 = m * C) :
    v * (A₀ * b - 2 * (2 * w + n')) = m * (b * R - C * (1 + u) - 4 * T) := by
  have hu : u = 1 + n' * v := by omega
  subst hu
  have E1 : A₀ * v + b * (1 + (1 + n' * v)) - m * R = 0 := by omega
  have E2 : v * w - 1 - m * T = 0 := by omega
  have E3 : b * b + 2 - m * C = 0 := by omega
  have key : v * (A₀ * b - 2 * (2 * w + n')) - m * (b * R - C * (1 + (1 + n' * v)) - 4 * T) =
      b * (A₀ * v + b * (1 + (1 + n' * v)) - m * R) - 4 * (v * w - 1 - m * T) -
        (1 + (1 + n' * v)) * (b * b + 2 - m * C) := by grind
  rw [E1, E2, E3] at key
  omega

/-- **(19).** With `b = 2y + 1`, `y² + y + 1 = mC`, `A₀v + uy - y² = mR` and `vw = 1 + mT`,
`v((n' - 2A₀)b + 3(2w + n')) = m(4n'vC - 2bR + 8C - 2bC + 6T)`. -/
theorem key19 {m n' u v w b y C A₀ R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T) (hy : b = 2 * y + 1)
    (hR : A₀ * v + (u * y - y * y) = m * R) (hC : y * y + y + 1 = m * C) :
    v * ((n' - 2 * A₀) * b + 3 * (2 * w + n')) = m * (4 * n' * v * C - 2 * b * R + 8 * C - 2 * b * C + 6 * T) := by
  have hu : u = 1 + n' * v := by omega
  subst hu hy
  have E1 : A₀ * v + ((1 + n' * v) * y - y * y) - m * R = 0 := by omega
  have E2 : v * w - 1 - m * T = 0 := by omega
  have E3 : y * y + y + 1 - m * C = 0 := by omega
  have key : v * ((n' - 2 * A₀) * (2 * y + 1) + 3 * (2 * w + n')) -
      m * (4 * n' * v * C - 2 * (2 * y + 1) * R + 8 * C - 2 * (2 * y + 1) * C + 6 * T) =
      (8 - 2 * (2 * y + 1) + 4 * n' * v) * (y * y + y + 1 - m * C) -
        2 * (2 * y + 1) * (A₀ * v + ((1 + n' * v) * y - y * y) - m * R) + 6 * (v * w - 1 - m * T) := by grind
  rw [E1, E2, E3] at key
  omega

/-- `m ∣ A₀'b - 2w - n'` over the inert fields, with `dg = 1 + mG`. -/
theorem cong177 {d g G m n' u v w b C A₀' R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T)
    (hg : d * g = 1 + m * G) (hR : d * A₀' * v + b * (1 + u) = m * R) (hC : b * b + d = m * C) :
    ∃ K, A₀' * b - 2 * w - n' = m * K := by
  have h1 := cancel hg (key177 hv hw hR hC)
  exact ⟨_, cancel hw h1⟩

/-- `m ∣ A₀b - 2w - n'` over `ℚ(i)`. -/
theorem cong178 {m n' u v w b C A₀ R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T)
    (hR : A₀ * v + b * (1 + u) = m * R) (hC : b * b + 1 = m * C) : ∃ K, A₀ * b - 2 * w - n' = m * K :=
  ⟨_, cancel hw (key178 hv hw hR hC)⟩

/-- `m ∣ A₀b - 2(2w + n')` over `ℚ(√-2)`. -/
theorem cong158 {m n' u v w b C A₀ R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T)
    (hR : A₀ * v + b * (1 + u) = m * R) (hC : b * b + 2 = m * C) : ∃ K, A₀ * b - 2 * (2 * w + n') = m * K :=
  ⟨_, cancel hw (key158 hv hw hR hC)⟩

/-- `m ∣ (n' - 2A₀)b + 3(2w + n')` over `ℚ(√-3)`. -/
theorem cong19 {m n' u v w b y C A₀ R T : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T) (hy : b = 2 * y + 1)
    (hR : A₀ * v + (u * y - y * y) = m * R) (hC : y * y + y + 1 = m * C) :
    ∃ K, (n' - 2 * A₀) * b + 3 * (2 * w + n') = m * K :=
  ⟨_, cancel hw (key19 hv hw hy hR hC)⟩

/-- **The phase of (177).** With `N = mn'`, `L = (2w + n')t + mK ≡ 1 + t (mod 2)`, `A₀'b - 2w - n' = mR` and
`m, n', A₀', b, c` odd, `2m ∣ ML + mt + A₀' N(γ)` for `N(γ) = Nct² - bMt + NM²`. -/
theorem phase177 {N m n' A₀' b w c M t L K R : Int} (hN : N = m * n') (hL : L = (2 * w + n') * t + m * K)
    (hR : A₀' * b - 2 * w - n' = m * R) (hm : m % 2 = 1) (hn : n' % 2 = 1) (hx : A₀' % 2 = 1)
    (hb : b % 2 = 1) (hc : c % 2 = 1) (hpar : L % 2 = (1 + t) % 2) :
    (M * L + m * t + A₀' * (N * c * t * t - b * M * t + N * M * M)) % (2 * m) = 0 := by
  have h0 := Inert2.line_phase (m := m) (n' := 1) (x' := A₀') (b := b) (h := -(2 * w + n')) (c := c) (M := M)
    (t := t) (L := L) (A := K) (R := R) (by rw [hL]; grind) (by omega) hm (by decide) hx hb (by omega) hc hpar
  obtain ⟨j, rfl⟩ : ∃ j, n' = 2 * j + 1 := ⟨n' / 2, by omega⟩
  have e : M * L + m * t + A₀' * (N * c * t * t - b * M * t + N * M * M) =
      (M * L + m * t + 1 * A₀' * (m * 1 * c * t * t - b * M * t + m * 1 * M * M)) +
        2 * m * (A₀' * j * (c * t * t + M * M)) := by rw [hN]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact h0

/-- **The phase of (178) at `b` odd.** With `N = mn'`, `L = 2(2w + n')t + mK` odd, `A₀b - 2w - n' = mR`, `n'`,
`A₀` odd and `c` even, `2m ∣ ML + A₀ N(γ)` for `N(γ) = Nct² - 2bMt + NM²`. -/
theorem phase178_odd {N m n' A₀ b w c M t L K R : Int} (hN : N = m * n') (hL : L = 2 * (2 * w + n') * t + m * K)
    (hR : A₀ * b - 2 * w - n' = m * R) (hLo : L % 2 = 1) (hn : n' % 2 = 1) (hx : A₀ % 2 = 1) (hc : c % 2 = 0) :
    (M * L + A₀ * (N * c * t * t - 2 * b * M * t + N * M * M)) % (2 * m) = 0 := by
  have h0 := Gaussian.phase_odd (m := m) (n' := 1) (x := A₀) (b := b) (h := -(2 * w + n')) (c := c) (M := M)
    (t := t) (L := L) (A := K) (R := R) (by rw [hL]; grind) (by omega) hLo (by decide) hx hc
  obtain ⟨j, rfl⟩ : ∃ j, n' = 2 * j + 1 := ⟨n' / 2, by omega⟩
  have e : M * L + A₀ * (N * c * t * t - 2 * b * M * t + N * M * M) =
      (M * L + 1 * A₀ * (m * 1 * c * t * t - 2 * b * M * t + m * 1 * M * M)) +
        2 * m * (A₀ * j * (c * t * t + M * M)) := by rw [hN]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact h0

/-- **The phase of (178) at `b` even.** As `phase178_odd` with `c` odd: `2m ∣ ML + mt + A₀ N(γ)`. -/
theorem phase178_even {N m n' A₀ b w c M t L K R : Int} (hN : N = m * n') (hL : L = 2 * (2 * w + n') * t + m * K)
    (hR : A₀ * b - 2 * w - n' = m * R) (hLo : L % 2 = 1) (hn : n' % 2 = 1) (hx : A₀ % 2 = 1) (hc : c % 2 = 1) :
    (M * L + m * t + A₀ * (N * c * t * t - 2 * b * M * t + N * M * M)) % (2 * m) = 0 := by
  have h0 := Gaussian.phase_even (m := m) (n' := 1) (x := A₀) (b := b) (h := -(2 * w + n')) (c := c) (M := M)
    (t := t) (L := L) (A := K) (R := R) (by rw [hL]; grind) (by omega) hLo (by decide) hx hc
  obtain ⟨j, rfl⟩ : ∃ j, n' = 2 * j + 1 := ⟨n' / 2, by omega⟩
  have e : M * L + m * t + A₀ * (N * c * t * t - 2 * b * M * t + N * M * M) =
      (M * L + m * t + 1 * A₀ * (m * 1 * c * t * t - 2 * b * M * t + m * 1 * M * M)) +
        2 * m * (A₀ * j * (c * t * t + M * M)) := by rw [hN]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact h0

/-- **The phase of (178) over all `k, l` at `8w`.** With `N = mn'`, `s = (2w + n')t + mK`, `A₀b - 2w - n' = mR`,
`A₀ + m = 2V` and `n'` odd, `2m ∣ 2M₁s + (A₀ + m) N(γ)` for `N(γ) = Nc't² - 2bM₁t + 2NM₁²`. -/
theorem phase178_plain {N m n' A₀ b w c M t s K R V : Int} (hN : N = m * n') (hs : s = (2 * w + n') * t + m * K)
    (hR : A₀ * b - 2 * w - n' = m * R) (hV : A₀ + m = 2 * V) (hn : n' % 2 = 1) :
    (2 * M * s + (A₀ + m) * (N * c * t * t - 2 * b * M * t + 2 * N * M * M)) % (2 * m) = 0 := by
  have h0 := Gaussian.phase_plain (m := m) (n' := 1) (x := A₀) (b := b) (h := -(2 * w + n')) (c := c) (M := M)
    (t := t) (s := s) (A := K) (R := R) (V := V) (by rw [hs]; grind) (by omega) (by omega)
  have h0' : (2 * M * s + (1 * A₀ + m) * (m * 1 * c * t * t - 2 * b * M * t + 2 * (m * 1) * M * M)) % (2 * m) = 0 := by
    rw [h0]; exact Int.mul_emod_right _ _
  obtain ⟨j, rfl⟩ : ∃ j, n' = 2 * j + 1 := ⟨n' / 2, by omega⟩
  have e : 2 * M * s + (A₀ + m) * (N * c * t * t - 2 * b * M * t + 2 * N * M * M) =
      (2 * M * s + (1 * A₀ + m) * (m * 1 * c * t * t - 2 * b * M * t + 2 * (m * 1) * M * M)) +
        2 * m * (j * ((A₀ + m) * (c * t * t + 2 * M * M))) := by rw [hN]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact h0'

/-- **`-α` keeps the phase of (178).** With `s = (2w + n')t + mK ≡ t`, `s₂ = -(2w + n')t + mK₂ ≡ t (mod 2)` and
`m` odd, `(-M)s₂ ≡ Ms (mod 2m)`. -/
theorem pm178 {m n' w t K K2 s s2 M : Int} (hs : s = (2 * w + n') * t + m * K) (hs2 : s2 = -(2 * w + n') * t + m * K2)
    (hp : s % 2 = t % 2) (hp2 : s2 % 2 = t % 2) (hm : m % 2 = 1) : (-M * s2 - M * s) % (2 * m) = 0 :=
  Gaussian.pm_phase (n' := 1) (h := -(2 * w + n')) (A := K) (A2 := K2) (by rw [hs]; grind) (by rw [hs2]; grind)
    hp hp2 hm

/-- **The phase of (158).** With `N = mn'`, `m`, `n'` odd, `8 ∣ A₀` and `A₀b - 2(2w + n') = mR`,
`8m ∣ -4(2w + n')Mt + A₀ N(γ) - 4mMt` for `N(γ) = NM² + 2bMt + Nct²`: `e(-(2w + n')Mt/(2m)) =
e(-A₀ N(γ)/(8m)) (-1)^{Mt}`. -/
theorem phase158 {N m n' A₀ b w c M t R : Int} (hN : N = m * n') (hm : m % 2 = 1) (hn : n' % 2 = 1)
    (hx : A₀ % 8 = 0) (hR : A₀ * b - 2 * (2 * w + n') = m * R) :
    (-4 * (2 * w + n') * M * t + A₀ * (N * M * M + 2 * b * M * t + N * c * t * t) - 4 * m * M * t) % (8 * m) = 0 := by
  have h0 := Sqrt2.line_phase (m := m) (n' := 1) (x := A₀) (b := b) (h := -(2 * w + n')) (c := c) (M := M) (t := t)
    (R := R) hm (by decide) hx (by omega) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, n' = 2 * j + 1 := ⟨n' / 2, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, A₀ = 8 * X := ⟨A₀ / 8, by omega⟩
  have e : -4 * (2 * w + (2 * j + 1)) * M * t + 8 * X * (N * M * M + 2 * b * M * t + N * c * t * t) - 4 * m * M * t =
      (4 * -(2 * w + (2 * j + 1)) * 1 * M * t + 8 * X * 1 * (m * 1 * M * M + 2 * b * M * t + m * 1 * c * t * t) -
        4 * m * M * t) + 8 * m * (X * 2 * j * (M * M + c * t * t)) := by rw [hN]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact h0

/-- **The phase of (19).** With `N(q) = N`, `Tr(q̄g) = b` odd, `m ∣ N(g)` prime to 6, `n' ≡ 1 (mod 6)`,
`A₀ ≡ 2 (mod 3)` and `m ∣ (n' - 2A₀)b + 3(2w + n')`, `12m ∣ -6(2w + n')TM - (n' - 2A₀)(N(Mq + 2Tg) - NM²)`:
the phase `e(-(2w + n')TM/(2m))` is `e((n' - 2A₀)(N(γ) - NM²)/(12m))`. -/
theorem phase19 (q g : ZW) (N m n' w b A₀ M T : Int) (hq : ZW.norm q = N) (htr : ZW.tr (ZW.conj q * g) = b)
    (hN0 : ZW.norm g % m = 0) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hn : n' % 6 = 1) (hb : b % 2 = 1)
    (hA : A₀ % 3 = 2) (hk : ((n' - 2 * A₀) * b + 3 * (2 * w + n')) % m = 0) :
    (-6 * (2 * w + n') * T * M - (n' - 2 * A₀) * (ZW.norm (M • q + (2 * T) • g) - N * M * M)) % (12 * m) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n' = 6 * j + 1 := ⟨n' / 6, by omega⟩
  obtain ⟨K, hK⟩ := Int.dvd_of_emod_eq_zero hk
  have hhb : (3 * -(2 * w + (6 * j + 1)) - (1 - 2 * (A₀ - 3 * j)) * b) % m = 0 := by
    have : 3 * -(2 * w + (6 * j + 1)) - (1 - 2 * (A₀ - 3 * j)) * b = m * (-K) := by
      have e : 3 * -(2 * w + (6 * j + 1)) - (1 - 2 * (A₀ - 3 * j)) * b =
          -((6 * j + 1 - 2 * A₀) * b + 3 * (2 * w + (6 * j + 1))) := by grind
      rw [e, hK]; grind
    rw [this]; exact Int.mul_emod_right _ _
  have h0 := poisson_phase_comp q g N m (-(2 * w + (6 * j + 1))) b (A₀ - 3 * j) M T hq htr hN0 hm2 hm3 (by omega) hb
    (by omega) hhb
  have e : -6 * (2 * w + (6 * j + 1)) * T * M - (6 * j + 1 - 2 * A₀) * (ZW.norm (M • q + (2 * T) • g) - N * M * M) =
      6 * -(2 * w + (6 * j + 1)) * T * M - (1 - 2 * (A₀ - 3 * j)) * (ZW.norm (M • q + (2 * T) • g) - N * M * M) := by
    grind
  rw [e]
  exact h0

/-- **The phase of (181).** With `N = mn'`, `s = (2w + n')t + mK ≡ t (mod 2)`, `(n' - 2A₀)b + 3(2w + n') = mK'`,
`A₀ ≡ 2 (mod 3)`, `n' ≡ 1 (mod 6)`, `m` prime to 6 and `b, c` odd, `6m ∣ 3Ms + (2A₀ - n')N(γ) - 3m(t + M)` for
`N(γ) = Nct² - bMt + NM²`. -/
theorem phase181 {N m n' A₀ b w c M t s K K' : Int} (hN : N = m * n') (hs : s = (2 * w + n') * t + m * K)
    (hK : (n' - 2 * A₀) * b + 3 * (2 * w + n') = m * K') (hA : A₀ % 3 = 2) (hn : n' % 6 = 1) (hm3 : m % 3 ≠ 0)
    (hm : m % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hst : s % 2 = t % 2) :
    (3 * M * s + (2 * A₀ - n') * (N * c * t * t - b * M * t + N * M * M) - 3 * m * (t + M)) % (6 * m) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n' = 6 * j + 1 := ⟨n' / 6, by omega⟩
  have h0 := Hex181.phase (m := m) (n1 := 1) (h := -(2 * w + (6 * j + 1))) (b := b) (x := A₀ - 3 * j) (c := c)
    (M := M) (t := t) (s := s) (K := K) (H := -K') (by rw [hs]; grind) (by grind) (by omega) hm3 hm (by decide)
    (by omega) hb hc hst
  have e : 3 * M * s + (2 * A₀ - (6 * j + 1)) * (N * c * t * t - b * M * t + N * M * M) - 3 * m * (t + M) =
      (3 * M * s + (2 * (A₀ - 3 * j) - 1) * 1 * (m * 1 * c * t * t - b * M * t + m * 1 * M * M) - 3 * m * (t + M)) +
        6 * m * (j * (2 * A₀ - (6 * j + 1)) * (c * t * t + M * M)) := by rw [hN]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact h0

/-- **Primary elements of (181).** With `m ≡ n' ≡ 1 (mod 6)` and `A₀ ≡ 2 (mod 3)`, `(mj + kA₀) + kn'ω` has `a` odd,
`b` even and `a + b ≡ 1 (mod 3)` exactly when `k` is even and `j ≡ 1 (mod 6)`. -/
theorem primary181 {m n' A₀ j k : Int} (hm : m % 6 = 1) (hn : n' % 6 = 1) (hA : A₀ % 3 = 2) :
    ((m * j + k * A₀) % 2 = 1 ∧ (k * n') % 2 = 0 ∧ (m * j + k * A₀ + k * n') % 3 = 1) ↔
      (k % 2 = 0 ∧ j % 6 = 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 6 * M + 1 := ⟨m / 6, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, n' = 6 * Y + 1 := ⟨n' / 6, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, A₀ = 3 * X + 2 := ⟨A₀ / 3, by omega⟩
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
  · obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
    have e1 : (6 * M + 1) * j + 2 * k' * (3 * X + 2) = j + 2 * (3 * M * j + 3 * k' * X + 2 * k') := by grind
    have e2 : 2 * k' * (6 * Y + 1) = 2 * (6 * k' * Y + k') := by grind
    have e3 : (6 * M + 1) * j + 2 * k' * (3 * X + 2) + 2 * k' * (6 * Y + 1) =
        j + 3 * (2 * M * j + 2 * k' * X + 2 * k' + 4 * k' * Y) := by grind
    rw [e3, e1, e2]
    omega
  · obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' + 1 := ⟨k / 2, by omega⟩
    have e2 : (2 * k' + 1) * (6 * Y + 1) = 2 * (6 * k' * Y + k' + 3 * Y) + 1 := by grind
    rw [e2]
    omega

/-- **The phase of (182).** With `N = mn'`, `s = (2w + n')t + mK ≡ t (mod 2)`, `(n' - 2A₀)b + 3(2w + n') = mK'`,
`b - 3ℓ = mL`, `A₀ ≡ 2 (mod 3)`, `m ≡ n' ≡ 1 (mod 6)` and `ℓ` odd, `12m ∣ 6Ms + (2A₀ - n')N(γ) - 3m(2A₀ - 1)M²` for
`N(γ) = 4NCt² - 6ℓtM + 3NM²`. -/
theorem phase182 {N m n' A₀ b l w C M t s K K' L : Int} (hN : N = m * n') (hs : s = (2 * w + n') * t + m * K)
    (hK : (n' - 2 * A₀) * b + 3 * (2 * w + n') = m * K') (hL : b - 3 * l = m * L) (hA : A₀ % 3 = 2)
    (hn : n' % 6 = 1) (hm : m % 6 = 1) (hl : l % 2 = 1) (hst : s % 2 = t % 2) :
    (6 * M * s + (2 * A₀ - n') * (4 * N * C * t * t - 6 * l * t * M + 3 * N * M * M) -
      3 * m * (2 * A₀ - 1) * M * M) % (12 * m) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n' = 6 * j + 1 := ⟨n' / 6, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, m = 6 * a + 1 := ⟨m / 6, by omega⟩
  have E1 : b - 3 * l - (6 * a + 1) * L = 0 := by omega
  have E2 : (6 * j + 1 - 2 * A₀) * b + 3 * (2 * w + (6 * j + 1)) - (6 * a + 1) * K' = 0 := by omega
  have key : -(2 * w + (6 * j + 1)) - (1 - 2 * (A₀ - 3 * j)) * l -
      (6 * a + 1) * ((2 * A₀ - (6 * j + 1)) * l - (2 * w + (6 * j + 1)) +
        2 * a * ((2 * A₀ - (6 * j + 1)) * L + K')) =
      2 * a * ((2 * A₀ - (6 * j + 1)) * (b - 3 * l - (6 * a + 1) * L) +
        ((6 * j + 1 - 2 * A₀) * b + 3 * (2 * w + (6 * j + 1)) - (6 * a + 1) * K')) := by grind
  rw [E1, E2] at key
  have h0 := Hex182.phase (m := 6 * a + 1) (n1 := 1) (h := -(2 * w + (6 * j + 1))) (B := l) (x := A₀ - 3 * j)
    (C := C) (M := M) (t := t) (s := s) (K := K)
    (H := (2 * A₀ - (6 * j + 1)) * l - (2 * w + (6 * j + 1)) + 2 * a * ((2 * A₀ - (6 * j + 1)) * L + K'))
    (by rw [hs]; grind) (by omega) (by omega) (by omega) (by decide) (by omega) hl hst
  have e : 6 * M * s + (2 * A₀ - (6 * j + 1)) * (4 * N * C * t * t - 6 * l * t * M + 3 * N * M * M) -
      3 * (6 * a + 1) * (2 * A₀ - 1) * M * M =
      (6 * M * s + (2 * (A₀ - 3 * j) - 1) * 1 * (4 * ((6 * a + 1) * 1) * C * t * t - 6 * l * t * M +
        3 * ((6 * a + 1) * 1) * M * M) - 3 * (6 * a + 1) * (2 * (A₀ - 3 * j) - 1) * M * M) +
        12 * (6 * a + 1) * (j * ((2 * A₀ - 6 * j - 1) * 2 * C * t * t + 3 * M * M * (A₀ - 3 * j - 1))) := by
    rw [hN]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact h0

/-- **Classes mod 3 of (182).** With `m ≡ n' ≡ 1 (mod 6)` and `A₀ ≡ 2 (mod 3)`, `β = (mj + kA₀) + kn'ω` has
`a + b ≡ j (mod 3)`, and at `j ≡ 1 (mod 3)`, `a ≡ 1 + 2k` and `b ≡ k`, so `β ≡ ω^k (mod 3)`. -/
theorem cube182 {m n' A₀ j k : Int} (hm : m % 6 = 1) (hn : n' % 6 = 1) (hA : A₀ % 3 = 2) :
    (m * j + k * A₀ + k * n') % 3 = j % 3 ∧
      (j % 3 = 1 → (m * j + k * A₀) % 3 = (1 + 2 * k) % 3 ∧ (k * n') % 3 = k % 3) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 6 * M + 1 := ⟨m / 6, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, n' = 6 * Y + 1 := ⟨n' / 6, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, A₀ = 3 * X + 2 := ⟨A₀ / 3, by omega⟩
  have e1 : (6 * M + 1) * j + k * (3 * X + 2) + k * (6 * Y + 1) = j + 3 * (2 * M * j + k * X + k + 2 * k * Y) := by
    grind
  have e2 : (6 * M + 1) * j + k * (3 * X + 2) = j + 2 * k + 3 * (2 * M * j + k * X) := by grind
  have e3 : k * (6 * Y + 1) = k + 3 * (2 * k * Y) := by grind
  rw [e1, e2, e3]
  omega

/-- **The class of `h` for (183).** On the line of `u` with `y = W²` and `w ≡ v⁻¹ (mod m)`: from `u - 1 = n'v`,
`vw = 1 + mT`, `A₀v + uy - y² = mR`, `W² + W + 1 = mC` and `b' - 2W - 1 = mB`, `(2w + n')b' - (2A₀ - n')` is a
multiple of `m`. -/
theorem class183 {m n' u v w A₀ W b R T C B : Int} (hv : u - 1 = n' * v) (hw : v * w = 1 + m * T)
    (hR : A₀ * v + (u * (W * W) - (W * W) * (W * W)) = m * R) (hW : W * W + W + 1 = m * C)
    (hb : b - 2 * W - 1 = m * B) :
    (2 * w + n') * b - (2 * A₀ - n') =
      m * (n' * (2 * C + B) + 2 * T * (A₀ + n' * (W * W)) - 2 * w * (R + W * (W - 1) * C - C - B)) := by
  have Ev : u - 1 - n' * v = 0 := by omega
  have Ew : v * w - 1 - m * T = 0 := by omega
  have ER : A₀ * v + (u * (W * W) - (W * W) * (W * W)) - m * R = 0 := by omega
  have EW : W * W + W + 1 - m * C = 0 := by omega
  have Eb : b - 2 * W - 1 - m * B = 0 := by omega
  have key : (2 * w + n') * b - (2 * A₀ - n') -
      m * (n' * (2 * C + B) + 2 * T * (A₀ + n' * (W * W)) - 2 * w * (R + W * (W - 1) * C - C - B)) =
      2 * w * (W * W) * (u - 1 - n' * v) + 2 * (A₀ + n' * (W * W)) * (v * w - 1 - m * T) -
      2 * w * (A₀ * v + (u * (W * W) - (W * W) * (W * W)) - m * R) -
      2 * ((W * W) * w - W * w - n' - w) * (W * W + W + 1 - m * C) + (n' + 2 * w) * (b - 2 * W - 1 - m * B) := by
    grind
  rw [Ev, Ew, ER, EW, Eb] at key
  simp only [Int.mul_zero, Int.add_zero, Int.sub_zero] at key
  omega

/-- **Classes mod 3 of (183).** With `m ≡ n' ≡ 1` and `A₀ ≡ 2 (mod 3)`, `(mj + kA₀) + kn'ω ≡ (j + 2k) + kω`. -/
theorem line183 {m n' A₀ j k : Int} (hm : m % 3 = 1) (hn : n' % 3 = 1) (hA : A₀ % 3 = 2) :
    (m * j + k * A₀) % 3 = (j + 2 * k) % 3 ∧ (k * n') % 3 = k % 3 := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 3 * M + 1 := ⟨m / 3, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, n' = 3 * Y + 1 := ⟨n' / 3, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, A₀ = 3 * X + 2 := ⟨A₀ / 3, by omega⟩
  have e1 : (3 * M + 1) * j + k * (3 * X + 2) = j + 2 * k + 3 * (M * j + k * X) := by grind
  have e2 : k * (3 * Y + 1) = k + 3 * (k * Y) := by grind
  rw [e1, e2]
  omega

/-- **Classes mod 9 of (183).** At `A₉ ≡ 5n' (mod 9)`, `(mj + kA₉) + kn'ω ≡ (mj + 5kn') + kn'ω`, the class of the
squarefree `mj + kn'(x₉ + ω)` at `x₉ ≡ 5`, so `Fermat183.kappa_table` covers every line. -/
theorem class9_183 {m n' A₉ j k : Int} (hA : (A₉ - 5 * n') % 9 = 0) :
    (m * j + k * A₉) % 9 = (m * j + k * n' * 5) % 9 := by
  obtain ⟨X, rfl⟩ : ∃ X, A₉ = 5 * n' + 9 * X := ⟨(A₉ - 5 * n') / 9, by omega⟩
  have e : m * j + k * (5 * n' + 9 * X) = m * j + k * n' * 5 + 9 * (k * X) := by grind
  rw [e]
  omega

/-- **The phase of `θ` in (183).** `Fermat183.phase_theta` at `h = 2w + n'` and `K = 2A₀ - n'`. -/
theorem phase183 {N m n' w A₀ b C D d t H : Int} (hN : N = m * n') (hC : b * b + 3 = 4 * N * C) (hD : C = m * D)
    (hH : (2 * w + n') * b - (2 * A₀ - n') = m * H) (hA : A₀ % 3 = 2) (hn : n' % 6 = 1) (hm : m % 6 = 1)
    (hb : b % 2 = 1) :
    (3 * m * d - 3 * m * t + 3 * (2 * w + n') * t * d + (2 * A₀ - n') * (C * d * d + b * d * t + N * t * t)) %
      (6 * m) = 0 := by
  subst hN
  exact Fermat183.phase_theta hC hD hH (by omega) hm (by omega) (by omega) hb (by omega)

/-- **The phase of `ϑ` in (183).** `Fermat183.phase_vartheta` at `h = 2w + n'` and `9K = 2A₉ - n'`. -/
theorem phase183v {N m n' w A₉ K b C D d t H : Int} (hN : N = m * n') (hC : b * b + 3 = 4 * N * C)
    (hD : C = m * D) (hK : 2 * A₉ - n' = 9 * K) (hH : (2 * w + n') * b - (2 * A₉ - n') = m * H) (hn : n' % 6 = 1)
    (hm : m % 6 = 1) (hb : b % 2 = 1) :
    (m * (d + t) + (2 * w + n') * t * d + K * (9 * C * d * d + 3 * b * d * t + N * t * t)) % (2 * m) = 0 := by
  subst hN
  rw [hK] at hH
  exact Fermat183.phase_vartheta hC hD hH hm (by omega) (by omega) hb (by omega)

/-- **Primary elements.** With `m ≡ n' ≡ 1 (mod 4)` and `A₀` odd, `mj + 2k₁(A₀ + n'i)` is primary exactly at
`j ≡ 1 (mod 4)`. -/
theorem primary_gen {m n' A₀ j k₁ : Int} (hm : m % 4 = 1) (hn : n' % 4 = 1) (hx : A₀ % 2 = 1) :
    ((m * j + 2 * k₁ * A₀) % 2 = 1 ∧ (m * j + 2 * k₁ * A₀ + 2 * k₁ * n') % 4 = 1) ↔ j % 4 = 1 := by
  obtain ⟨X, rfl⟩ : ∃ X, A₀ = 2 * X + 1 := ⟨A₀ / 2, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, n' = 4 * Y + 1 := ⟨n' / 4, by omega⟩
  have e : m * j + 2 * k₁ * (2 * X + 1) + 2 * k₁ * (4 * Y + 1) = m * j + 4 * (k₁ * (X + 2 * Y + 1)) := by grind
  have e2 : m * j + 2 * k₁ * (2 * X + 1) = m * j + 2 * (k₁ * (2 * X + 1)) := by grind
  have h4 := Gaussian.mul_one_mod4 (j := j) hm
  rw [e, e2]
  omega

/-- **The squarefree lattice fails.** If `p` divides `m` and `A₀` and `A₀v + B = mR`, then `p ∣ B`. -/
theorem shape_fails {p m m' a A₀ v B R : Int} (hm : m = p * m') (hA : A₀ = p * a) (hR : A₀ * v + B = m * R) :
    B = p * (m' * R - a * v) := by
  subst hm hA
  have : B = p * m' * R - p * a * v := by omega
  rw [this]; grind

/-! ## Models -/

/-- the first `x < k` with `p x`, or `k` -/
def first (k : Nat) (p : Nat → Bool) : Nat := ((List.range k).find? p).getD k

/-- `n'`, `m`, `v`, `A₀ = r + cm·k` with `k < m` and `A₀v + B(u) ≡ 0 (mod m)`, and `w ≡ v⁻¹ (mod m)` -/
def recipe (N cm r : Nat) (B : Nat → Int) (u : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let n' := Nat.gcd (u - 1) N
  let m := N / n'
  let v := (u - 1) / n'
  let a := r + cm * first m fun k => (((r + cm * k) * v : Int) + B u) % m == 0
  let w := first m fun w => (v * w) % m == 1 % m
  (n', m, v, a, w)

/-- the recipe's hypotheses and the congruence `key` at the line of `u` -/
def lineOk (N cm r : Nat) (B : Nat → Int) (key : Nat → Nat → Nat → Nat → Int) (u : Nat) : Bool :=
  let (n', m, v, a, w) := recipe N cm r B u
  n' * m == N && n' * v + 1 == u && a < r + cm * m && Nat.gcd v m == 1 && (v * w) % m == 1 % m && key n' m a w % m == 0

/-- `lineOk` at every unit `u` mod `N` -/
def allLines (N cm r : Nat) (B : Nat → Int) (key : Nat → Nat → Nat → Nat → Int) : Bool :=
  (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || lineOk N cm r B key (u + 1)

/-- `(d, N, b)` over the inert fields, `b` odd with `b² ≡ -d (mod 4N²)` -/
def t177 : List (Nat × Nat × Nat) := [(11, 9, 31), (11, 27, 1003), (11, 25, 817), (19, 25, 691), (19, 49, 325),
  (43, 121, 23695)]

/-- `(D, N, b)` over `ℚ(i)` (`D = 1`, `b` of both parities) and `ℚ(√-2)` (`D = 2`), `b² ≡ -D (mod N²)` -/
def t178 : List (Nat × Nat) := [(25, 807), (25, 182), (125, 14557), (125, 30182), (169, 239), (169, 28800)]
def t158 : List (Nat × Nat) := [(9, 103), (27, 1237), (81, 2695), (121, 1917)]

/-- `(N, b, y)` over `ℚ(√-3)`, `b` odd with `b² ≡ -3 (mod 4N²)` and `y = (b - 1)/2 mod N` -/
def t19 : List (Nat × Nat × Nat) := [(49, 2095, 18), (169, 15255, 22), (343, 165363, 18)]

/-- `(N, b, b₃)` over `ℚ(√-3)` for (182): `b₃ ≡ 3 (mod 6)`, `b₃ ≡ b (mod N²)`, `ℓ = b₃/3` odd with
`3ℓ² + 1 ≡ 0 (mod 4N²)` -/
def t182 : List (Int × Int × Int) := [(49, 2095, 6897), (169, 15255, 15255), (343, 165363, 165363)]

theorem roots182 : t182.all (fun (N, b, b3) => b3 % 6 == 3 && (b3 - b) % (N * N) == 0 && (b3 / 3) % 2 == 1 &&
    (3 * (b3 / 3) * (b3 / 3) + 1) % (4 * N * N) == 0) = true ∧
    t182.map (fun (N, b, _) => (N.toNat, b.toNat)) = t19.map (fun (N, b, _) => (N, b)) := by
  decide

/-- the hypotheses of `class183`, `phase183` and `phase183v` at the line of `u`, with `A₉ ≡ A₀ (mod m)` and
`A₉ ≡ 5n' (mod 9)` -/
def line183Ok (N b y : Nat) (u : Nat) : Bool :=
  let (n', m, v, a, w) := recipe N 3 2 (fun u => (u * y : Int) - y * y) u
  let a9 := a + m * first 9 fun k => ((a + m * k : Int) - 5 * n') % 9 == 0
  let h : Int := 2 * w + n'
  n' * m == N && n' * v + 1 == u && a < 2 + 3 * m && Nat.gcd v m == 1 && (v * w) % m == 1 % m &&
    m % 6 == 1 && n' % 6 == 1 && a % 3 == 2 && a9 < a + 9 * m &&
    (h * b - (2 * a - n')) % m == 0 && ((2 * a9 : Int) - n') % 9 == 0 && (h * b - (2 * a9 - n')) % m == 0

/-- at `N`, `b' ≡ 3 (mod 6)` with `b'² ≡ -3 (mod 4N²)`, `W = (b' - 1)/2 mod N`, `y = W² mod N`, and `line183Ok` at
every line -/
def ok183 (N b W y : Nat) : Bool :=
  b % 6 == 3 && (b * b + 3) % (4 * N * N) == 0 && W == (b - 1) / 2 % N && (W * W + W + 1) % N == 0 &&
    y == W * W % N && (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || line183Ok N b y (u + 1)

/-- **Models of (183).** At `N = 49`, 169 and 343, `b'` and `W` meet the conditions of (183), and the recipe meets the
hypotheses of `class183`, `phase183` and `phase183v` at every line. -/
theorem models183 : ok183 49 6897 18 30 = true ∧ ok183 169 15255 22 146 = true ∧ ok183 343 165363 18 324 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem roots : t177.all (fun (d, N, b) => b % 2 == 1 && (b * b + d) % (4 * N * N) == 0) = true ∧
    t178.all (fun (N, b) => (b * b + 1) % (N * N) == 0) = true ∧
    t158.all (fun (N, b) => (b * b + 2) % (N * N) == 0) = true ∧
    t19.all (fun (N, b, y) => b % 2 == 1 && (b * b + 3) % (4 * N * N) == 0 && y == (b - 1) / 2 % N) = true := by
  decide

/-- **Models.** The recipe meets every hypothesis of `cong177`, `cong178`, `cong158` and `cong19`, and their
congruences hold, at every line of 19 `(N, b)`. -/
theorem models :
    t177.all (fun (d, N, b) => allLines N (2 * d) d (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => ((a / d) * b : Int) - 2 * w - n')) = true ∧
    t178.all (fun (N, b) => allLines N 2 1 (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => (a * b : Int) - 2 * w - n')) = true ∧
    t158.all (fun (N, b) => allLines N 8 0 (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => (a * b : Int) - 2 * (2 * w + n'))) = true ∧
    t19.all (fun (N, b, y) => allLines N 3 2 (fun u => (u * y : Int) - y * y)
      (fun n' _ a w => ((n' : Int) - 2 * a) * b + 3 * (2 * w + n'))) = true := by
  decide +kernel

/-- the line set `{a + cθ : a(1 - u) ≡ cB(u) (mod N)}` and the lattice `mℤ + (A₀ + n'θ)ℤ` agree over a period -/
def membersOk (N cm r : Nat) (B : Nat → Int) (u : Nat) : Bool :=
  let (n', m, _, a₀, _) := recipe N cm r B u
  (List.range N).all fun a => (List.range N).all fun c =>
    (((a : Int) * (1 - u) - c * B u) % N == 0) ==
      (c % n' == 0 && ((a : Int) - (c / n' : Nat) * a₀) % m == 0)

/-- **Members.** The line set is the lattice at every line of `N = 25` over `ℚ(i)` at `b` odd and even, of
`N = 9` and 27 over `ℚ(√-2)`, and at the six lines of `N = 49` over `ℚ(√-3)` with `u ≡ 1 (mod 7)`, where
`gcd(m, n') = 7`. -/
theorem members :
    (List.range 25).all (fun u => Nat.gcd (u + 1) 25 != 1 ||
      membersOk 25 2 1 (fun u => (807 * (1 + u) : Nat)) (u + 1)) = true ∧
    (List.range 25).all (fun u => Nat.gcd (u + 1) 25 != 1 ||
      membersOk 25 2 1 (fun u => (182 * (1 + u) : Nat)) (u + 1)) = true ∧
    (List.range 9).all (fun u => Nat.gcd (u + 1) 9 != 1 ||
      membersOk 9 8 0 (fun u => (103 * (1 + u) : Nat)) (u + 1)) = true ∧
    (List.range 27).all (fun u => Nat.gcd (u + 1) 27 != 1 ||
      membersOk 27 8 0 (fun u => (1237 * (1 + u) : Nat)) (u + 1)) = true ∧
    [8, 15, 22, 29, 36, 43].all (membersOk 49 3 2 (fun u => (u * 18 : Int) - 18 * 18)) = true := by
  decide +kernel

/-- **The squarefree lattice fails.** At `u = p + 1` and `N = p²`, `n' = m = p`, and no `A₀ = px` in its class
meets the line: over `ℚ(i)` at `N = 25`, over `ℚ(√-2)` at `N = 9` and over `ℚ(√-3)` at `N = 49`. -/
theorem old_shapes :
    recipe 25 2 1 (fun u => (807 * (1 + u) : Nat)) 6 = (5, 5, 1, 1, 1) ∧
    (List.range 10).all (fun x => (5 * x) % 2 == 0 || ((5 * x * 1 + 807 * 7 : Int)) % 5 != 0) = true ∧
    recipe 9 8 0 (fun u => (103 * (1 + u) : Nat)) 4 = (3, 3, 1, 16, 1) ∧
    (List.range 24).all (fun x => (3 * x) % 8 != 0 || ((3 * x * 1 + 103 * 5 : Int)) % 3 != 0) = true ∧
    recipe 49 3 2 (fun u => (u * 18 : Int) - 18 * 18) 8 = (7, 7, 1, 5, 1) ∧
    (List.range 21).all (fun x => (7 * x) % 3 != 2 || ((7 * x * 1 + (8 * 18 - 18 * 18) : Int)) % 7 != 0) = true := by
  decide

end ThetaLaws.Powers
