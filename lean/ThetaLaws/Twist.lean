import ThetaLaws.Expansion

/-!
# The Fourier coefficients of the twisted expansion

The same as `Expansion.lean` for `E'`, the sum over `β ≡ 1 (mod 2√-3)` weighted by `(-2/Nβ)`. The weight
`c'(j, k) = (-2/Nβ) [β ≡ 1 mod 2√-3]` is periodic mod 24, so Hecke's expansion runs over `ζ₂₄`. This file
models `ℤ[ζ₂₄] = ℤ[x]/(x⁸ - x⁴ + 1)` and checks, for `M ≤ 200` and every line, the README's

`(2√3ν/π) E' = a' + (-1/p) ηα'`, with `a' = conj[Θ_K(8z/3) - A(2z/3)]` and `α' = conj A_χ(z/6)`.
-/

namespace ThetaLaws

open ZW

/-- `Σ cᵢ ζ^i` in `ℤ[ζ₂₄]`, `i < 8`, with `ζ⁸ = ζ⁴ - 1` -/
structure Z24 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
deriving DecidableEq, Repr

namespace Z24

instance : Add Z24 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4,
  x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩⟩
instance : HSMul Int Z24 Z24 := ⟨fun m x => ⟨m * x.c0, m * x.c1, m * x.c2, m * x.c3, m * x.c4,
  m * x.c5, m * x.c6, m * x.c7⟩⟩

def zero : Z24 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- times `ζ`, using `ζ⁸ = ζ⁴ - 1` -/
def mulX (x : Z24) : Z24 := ⟨-x.c7, x.c0, x.c1, x.c2, x.c3 + x.c7, x.c4, x.c5, x.c6⟩

/-- `ζ^e` for `e < 24`, as a table -/
def xpow : Nat → Z24
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
  | 8 => ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩
  | 9 => ⟨0, -1, 0, 0, 0, 1, 0, 0⟩
  | 10 => ⟨0, 0, -1, 0, 0, 0, 1, 0⟩
  | 11 => ⟨0, 0, 0, -1, 0, 0, 0, 1⟩
  | 12 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
  | 13 => ⟨0, -1, 0, 0, 0, 0, 0, 0⟩
  | 14 => ⟨0, 0, -1, 0, 0, 0, 0, 0⟩
  | 15 => ⟨0, 0, 0, -1, 0, 0, 0, 0⟩
  | 16 => ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
  | 17 => ⟨0, 0, 0, 0, 0, -1, 0, 0⟩
  | 18 => ⟨0, 0, 0, 0, 0, 0, -1, 0⟩
  | 19 => ⟨0, 0, 0, 0, 0, 0, 0, -1⟩
  | 20 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
  | 21 => ⟨0, 1, 0, 0, 0, -1, 0, 0⟩
  | 22 => ⟨0, 0, 1, 0, 0, 0, -1, 0⟩
  | 23 => ⟨0, 0, 0, 1, 0, 0, 0, -1⟩
  | _ => zero

/-- the table is the powers of `ζ`, and `ζ` has order 24: `ζ¹² = -1` -/
theorem xpow_spec : (List.range 23).all (fun e => xpow (e + 1) == mulX (xpow e)) ∧
    mulX (xpow 23) = xpow 0 ∧ xpow 12 = (-1 : Int) • xpow 0 := by
  decide

/-- `i = ζ⁶` squares to -1, and `ω = ζ⁸` has `1 + ω + ω² = 0` -/
theorem units : xpow 12 + xpow 0 = zero ∧ xpow 0 + xpow 8 + xpow 16 = zero := by decide

end Z24

/-- `c'(β) = (-2/Nβ)` when `β ≡ 1 (mod 2√-3)`, else 0 -/
def cTwB (b : ZW) : Int :=
  if b.a % 2 = 1 ∧ b.b % 2 = 0 ∧ (b.a + b.b) % 3 = 1 then chi8 (norm b) else 0

/-- `c'(j, k)` on a line -/
def cTw (line : Option Int) (p j k : Int) : Int := cTwB (beta line p j k)

theorem cTwB_congr (b b' : ZW) (ha : b.a % 24 = b'.a % 24) (hb : b.b % 24 = b'.b % 24) :
    cTwB b = cTwB b' := by
  have h1 : b.a % 2 = b'.a % 2 := by omega
  have h2 : b.b % 2 = b'.b % 2 := by omega
  have h3 : (b.a + b.b) % 3 = (b'.a + b'.b) % 3 := by omega
  have h4 : chi8 (norm b) = chi8 (norm b') := by
    apply chi8_congr; simp only [norm]; emod_congr
  simp only [cTwB, h1, h2, h3, h4]

/-- `c'` is periodic mod 24 in `j` and `k`, and depends only on `p` and `x` mod 24. So the checks below at
`p = 7, 13, 19, 73` and `x ≡ 2 (mod 3)` below 24 cover every prime `p ≡ 1 (mod 3)` and every line. -/
theorem cTw_periodic (line : Option Int) (p j k : Int) :
    cTw line p j k = cTw (line.map (· % 24)) (p % 24) (j % 24) (k % 24) := by
  obtain ⟨ha, hb⟩ := beta_congr24 line p j k
  exact cTwB_congr _ _ ha hb

/-- `tab'(k, n) = Σ_{j < 24} (ζ^{nj} c'(j, k) - ζ^{-nj} c'(j, -k))` -/
def tabTw (line : Option Int) (p : Int) (k n : Nat) : Z24 :=
  (List.range 24).foldl (fun acc (j : Nat) =>
    let c1 := cTw line p j (k % 24)
    let c2 := cTw line p j ((24 - k % 24) % 24)
    -- skip the zero terms, which are most of them
    let acc := if c1 = 0 then acc else acc + c1 • Z24.xpow (n * j % 24)
    if c2 = 0 then acc else acc + (-c2) • Z24.xpow ((24 - n * j % 24) % 24)) Z24.zero

/-- `tab'` on `k, n < 24`, computed once -/
def tabTwAll (line : Option Int) (p : Int) : List (List Z24) :=
  (List.range 24).map fun k => (List.range 24).map fun n => tabTw line p k n

/-- `T'(M) = Σ_{kn = M} tab'(k, n)`; the coefficient of `e^{2πiMz/24}` is `-(πi/12) T'(M)` -/
def coefTw (line : Option Int) (p : Int) (M : Nat) : Z24 :=
  let tb := tabTwAll line p
  (List.range M).foldl (fun acc i =>
    if M % (i + 1) = 0 then acc + (tb.getD ((i + 1) % 24) []).getD (M / (i + 1) % 24) Z24.zero
    else acc) Z24.zero

theorem tabTwAll_eq (line : Option Int) (p : Int) (k n : Nat) :
    ((tabTwAll line p).getD (k % 24) []).getD (n % 24) Z24.zero = tabTw line p k n := by
  have hk : k % 24 < 24 := Nat.mod_lt _ (by decide)
  have hn : n % 24 < 24 := Nat.mod_lt _ (by decide)
  simp only [tabTwAll, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    List.getElem?_range hn, Option.map_some, Option.getD_some]
  simp only [tabTw, Nat.mod_mod, Nat.mul_mod n, Nat.mul_mod (n % 24)]
  have e : ((k % 24 : Nat) : Int) % 24 = (k : Int) % 24 := by omega
  rw [e]

/-- `T'(M) = 2√-3 R(M)`, where `R(M)` is the coefficient of `e^{2πiMz/24}` in
`Θ_K(8z/3) - A(2z/3) + (-1/p) η̄ A_χ(z/6)`, with `η̄ = -(-1)^x i`, `i = ζ⁶` and `√-3 = 1 + 2ζ⁸`:
`6r(M/64)` for `64 ∣ M`, `-2r(M/16)` for `M ≡ 16 (mod 32)`, and `-(−1/p)(-1)^x i · 2r(M/4) (-1/(M/4))` for
`M ≡ 4 (mod 8)`. -/
def expectedTw (line : Option Int) (p : Int) (M : Nat) : Z24 :=
  let A : Int := (if M % 64 = 0 then 6 * r (M / 64) else 0) - (if M % 32 = 16 then 2 * r (M / 16) else 0)
  let B : Int := if M % 8 = 4 then -(chi4 p * lineSign line * 2 * r (M / 4) * chi4 (M / 4 : Nat)) else 0
  (2 * A) • (Z24.xpow 0 + (2 : Int) • Z24.xpow 8) + (2 * B) • (Z24.xpow 6 + (2 : Int) • Z24.xpow 14)

/-- the check at every `M ≤ top` -/
def checkTw (line : Option Int) (p : Int) (top : Nat) : Bool :=
  (List.range top).all fun i => coefTw line p (i + 1) == expectedTw line p (i + 1)

/-- every line at `p` -/
def checkTwAll (p : Int) (top : Nat) : Bool :=
  checkTw none p top && [2, 5, 8, 11, 14, 17, 20, 23].all fun x => checkTw (some x) p top

/-- The twisted expansion `(2√3ν/π) E' = a' + (-1/p) ηα'`, coefficient by coefficient, for `M ≤ 200` at
every line of `p ≡ 7 (mod 24)`. One theorem per class of `p` keeps the kernel's cache small. -/
theorem expansion_twist_7 : checkTwAll 7 200 := by decide +kernel

/-- the same at `p ≡ 13 (mod 24)` -/
theorem expansion_twist_13 : checkTwAll 13 200 := by decide +kernel

/-- the same at `p ≡ 19 (mod 24)` -/
theorem expansion_twist_19 : checkTwAll 19 200 := by decide +kernel

/-- the same at `p ≡ 1 (mod 24)` -/
theorem expansion_twist_73 : checkTwAll 73 200 := by decide +kernel

/-- with `cTw_periodic`, every prime `p ≡ 1 (mod 3)` and every line -/
theorem expansion_twist :
    checkTwAll 7 200 ∧ checkTwAll 13 200 ∧ checkTwAll 19 200 ∧ checkTwAll 73 200 :=
  ⟨expansion_twist_7, expansion_twist_13, expansion_twist_19, expansion_twist_73⟩

/-- `Σ_j c'(j, a)` -/
def colSumTw (line : Option Int) (p : Int) (a : Nat) : Int :=
  (List.range 24).foldl (fun acc (j : Nat) => acc + cTw line p j a) 0

/-- The constant term. `c'(a, 0) = [a ≡ 1 mod 6]`, so the cotangent part is
`(π/24) Σ_{a ≡ 1 (6)} cot(πa/24) = (π/24) · 4 cot(π/6) = π/(2√3)`, giving the constant 1 of `Θ_K(8z/3)`; and
`Σ_{a=1}^{23} (1 - 2a/24) Σ_j c'(j, a) = 0`. -/
def constTwOK (line : Option Int) (p : Int) : Bool :=
  (List.range 24).all (fun a => cTw line p a 0 == if a % 6 = 1 then 1 else 0) &&
    (List.range 23).foldl (fun acc (i : Nat) => acc + (24 - 2 * ((i : Int) + 1)) * colSumTw line p (i + 1)) 0 == 0

theorem expansion_twist_constant :
    [7, 13, 19, 73].all fun p => constTwOK none p && [2, 5, 8, 11, 14, 17, 20, 23].all fun x =>
      constTwOK (some x) p := by
  decide +kernel

/-- the control: with `-η` for `η` the check fails at `M = 4` -/
theorem expansion_twist_control : coefTw (some 2) 7 4 ≠ (-1 : Int) • expectedTw (some 2) 7 4 := by
  decide +kernel

end ThetaLaws
