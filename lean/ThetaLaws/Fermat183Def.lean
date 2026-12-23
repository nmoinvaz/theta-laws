import ThetaLaws.Hex182Def

/-!
# Law (183): definitions of the finite checks

The sixth root `ζ_β`, the character `χ₋₃`, the divisor sum `dsum`, `κ(β)` and its table `kform`, the coefficients
`ftab` and `r3` of `Θ₃`, and the test `lineOk` of a line. `Fermat183.lean` states the checks; they are in the
files named there and in `docs/lean-2.md`.
-/

namespace ThetaLaws.Fermat183

open ThetaLaws (ZW)
open ThetaLaws.Hex182 (wpow bTwice)

/-- the sixth root of unity `≡ a + bω (mod 3)`, and 0 when `3 ∣ N(a + bω)` -/
def zeta (a b : Int) : ZW :=
  if a % 3 = 1 ∧ b % 3 = 0 then ⟨1, 0⟩ else if a % 3 = 0 ∧ b % 3 = 1 then ⟨0, 1⟩
  else if a % 3 = 2 ∧ b % 3 = 2 then ⟨-1, -1⟩ else if a % 3 = 2 ∧ b % 3 = 0 then ⟨-1, 0⟩
  else if a % 3 = 0 ∧ b % 3 = 2 then ⟨0, -1⟩ else if a % 3 = 1 ∧ b % 3 = 1 then ⟨1, 1⟩ else ⟨0, 0⟩

/-- `χ₋₃(n) = (n/3)` -/
def chi (n : Int) : Int := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- `Σ_{km = N} g(k, m)` -/
def dsum (g : Int → Int → Int) (N : Nat) : Int :=
  (List.range (N + 1)).foldl (fun acc k => if k ≠ 0 ∧ N % k = 0 then acc + g k (N / k) else acc) 0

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

/-- the check of `expansion3` at `N = i + 1` -/
def exp3Ok (i : Nat) : Bool := 6 * dsum (fun k m => chi (k + m)) (i + 1) == bTwice false (i + 1)

/-- the check of `expansion9` at `N = i + 1` -/
def exp9Ok (i : Nat) : Bool := dsum ftab (i + 1) == r3 (i + 1)

/-- the line of `u`: `m = ∏ p` over `p ∣ n` with `u ≢ 1 (mod p)`, `x ≡ 2 (mod 3)` with `u(x + W²) ≡ x + W`,
`h` odd with `h(u - 1) ≡ u + 1`, and `x₉ ≡ 5 (mod 9)` with `x₉ ≡ x (mod m)`; then the hypotheses of the phases -/
def lineOk (n : Nat) (ps : List Nat) (b W u : Nat) : Bool :=
  let m := ps.foldl (fun acc p => if (u - 1) % p != 0 then acc * p else acc) 1
  let n1 := n / m
  let x := Hex181.first (3 * m) fun x => x % 3 == 2 && (((u : Int) * (x + W * W) - (x + W)) % m == 0)
  let h := Hex181.first (2 * m) fun h => h % 2 == 1 && (((h : Int) * ((u : Int) - 1) - (u + 1)) % m == 0)
  let x9 := Hex181.first (9 * m) fun y => y % 9 == 5 && (((y : Int) - x) % m == 0)
  m % 6 == 1 && n1 % 6 == 1 && m * n1 == n && x < 3 * m && h < 2 * m && x9 < 9 * m && x9 % 9 == 5 &&
    ((h : Int) * b - (2 * x - 1)) % m == 0 && ((h : Int) * b - (2 * x9 - 1)) % m == 0 &&
    (2 * x - 1) % 3 == 0 && (2 * x9 - 1) % 9 == 0

end ThetaLaws.Fermat183
