import ThetaLaws.Hex181

/-!
# Law (182): definitions of the finite checks

The classes `ζ`, `j(β)`, the weights and Lipschitz's table `tab` and `hform`, the sums `heckeSum` and `lip`, the
Borweins' coefficient `bTwice` and the test `lineOk` of a line. `Hex182.lean` states the checks; they are in the
files named there and in `docs/lean-2.md`.
-/

namespace ThetaLaws.Hex182

open ThetaLaws (ZW)

/-- the cube root `ζ ≡ β (mod 2)` as an exponent: `1, ω, ω²` at `(a, b) ≡ (1, 0), (0, 1), (1, 1)` -/
def zidx (a b : Int) : Int := if a % 2 = 1 ∧ b % 2 = 0 then 0 else if a % 2 = 0 ∧ b % 2 = 1 then 1 else 2

/-- `j(β)` with `β ≡ ω^j (mod 3)`, at `(a, b) ≡ (1, 0), (0, 1), (2, 2) (mod 3)` -/
def jidx (a b : Int) : Int := if a % 3 = 1 ∧ b % 3 = 0 then 0 else if a % 3 = 0 ∧ b % 3 = 1 then 1 else 2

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

/-- `Σ_{a=1}^{5} (3 - a) Σ_j weight(j, a)`, which is `-9/(√-3)` times Hecke's correction in units of `2√3/π` -/
def heckeSum (c e x : Int) : ZW :=
  (List.range 5).foldl (fun acc (a : Nat) =>
    let a : Int := a + 1
    acc + (3 - a) • (List.range 6).foldl (fun s (j : Nat) => s + weight c e x j a) ⟨0, 0⟩) ⟨0, 0⟩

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

/-- the check of `expansion` at `N = i + 1` -/
def expOk (i : Nat) : Bool :=
  let N := i + 1
  [1, 2].all fun c => [0, 1].all fun x =>
    (2 : Int) • lip c 1 x N ==
      (⟨if N % 4 = 0 then bTwice false (N / 4) else 0, 0⟩ : ZW) +
        (if N % 2 = 1 then ((if (c + x) % 2 = 0 then 1 else -1 : Int) * bTwice true N) • (⟨1, 2⟩ : ZW)
        else ⟨0, 0⟩)

/-- the check of `vanishing` at `N = i + 1` -/
def vanOk (i : Nat) : Bool :=
  [0, 1].all fun x => lip 0 1 x (i + 1) == ⟨0, 0⟩ && lip 1 2 x (i + 1) == ⟨0, 0⟩ &&
    lip 2 2 x (i + 1) == ⟨0, 0⟩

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

end ThetaLaws.Hex182
