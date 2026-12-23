import ThetaLaws.TwistDef

/-!
# The fourth line: definitions

The weight `c''(β) = (2/Nβ) [β ≡ 1 mod 2√-3]`, its table, the coefficient `T''(M)`, the expected value and the
checks `checkTw2All` and `constTw2OK`. `Composite19.lean` states the expansion; its checks are in the files named
there and in `docs/lean-2.md`.
-/

namespace ThetaLaws

open ZW

/-- `χ₈(n) = (2/n)`: `+1` for `n ≡ ±1`, `-1` for `n ≡ ±3 (mod 8)`, 0 for even `n` -/
def chi8p (n : Int) : Int :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

/-- `c''(β) = (2/Nβ)` when `β ≡ 1 (mod 2√-3)`, else 0 -/
def cTw2B (b : ZW) : Int :=
  if b.a % 2 = 1 ∧ b.b % 2 = 0 ∧ (b.a + b.b) % 3 = 1 then chi8p (norm b) else 0

def cTw2 (line : Option Int) (p j k : Int) : Int := cTw2B (beta line p j k)

/-- `tab''(k, n) = Σ_{j < 24} (ζ^{nj} c''(j, k) - ζ^{-nj} c''(j, -k))` -/
def tabTw2 (line : Option Int) (p : Int) (k n : Nat) : Z24 :=
  (List.range 24).foldl (fun acc (j : Nat) =>
    let c1 := cTw2 line p j (k % 24)
    let c2 := cTw2 line p j ((24 - k % 24) % 24)
    let acc := if c1 = 0 then acc else acc + c1 • Z24.xpow (n * j % 24)
    if c2 = 0 then acc else acc + (-c2) • Z24.xpow ((24 - n * j % 24) % 24)) Z24.zero

def tabTw2All (line : Option Int) (p : Int) : List (List Z24) :=
  (List.range 24).map fun k => (List.range 24).map fun n => tabTw2 line p k n

/-- `T''(M) = Σ_{kn = M} tab''(k, n)`; the coefficient of `e^{2πiMz/24}` is `-(πi/12) T''(M)` -/
def coefTw2 (line : Option Int) (p : Int) (M : Nat) : Z24 :=
  let tb := tabTw2All line p
  (List.range M).foldl (fun acc i =>
    if M % (i + 1) = 0 then acc + (tb.getD ((i + 1) % 24) []).getD (M / (i + 1) % 24) Z24.zero
    else acc) Z24.zero

/-- the coefficient of `Θ_K(8z/3) - A(2z/3) - (-1/p) η̄ A_χ(z/6)`, times `2√-3`: `expectedTw` with the
`A_χ` part negated -/
def expectedTw2 (line : Option Int) (p : Int) (M : Nat) : Z24 :=
  let A : Int := (if M % 64 = 0 then 6 * r (M / 64) else 0) - (if M % 32 = 16 then 2 * r (M / 16) else 0)
  let B : Int := if M % 8 = 4 then chi4 p * lineSign line * 2 * r (M / 4) * chi4 (M / 4 : Nat) else 0
  (2 * A) • (Z24.xpow 0 + (2 : Int) • Z24.xpow 8) + (2 * B) • (Z24.xpow 6 + (2 : Int) • Z24.xpow 14)

def checkTw2 (line : Option Int) (p : Int) (top : Nat) : Bool :=
  (List.range top).all fun i => coefTw2 line p (i + 1) == expectedTw2 line p (i + 1)

def checkTw2All (p : Int) (top : Nat) : Bool :=
  checkTw2 none p top && [2, 5, 8, 11, 14, 17, 20, 23].all fun x => checkTw2 (some x) p top

def colSumTw2 (line : Option Int) (p : Int) (a : Nat) : Int :=
  (List.range 24).foldl (fun acc (j : Nat) => acc + cTw2 line p j a) 0

/-- the constant term is that of `E'`: `c''(a, 0) = [a ≡ 1 mod 6]` and the column sums cancel -/
def constTw2OK (line : Option Int) (p : Int) : Bool :=
  (List.range 24).all (fun a => cTw2 line p a 0 == if a % 6 = 1 then 1 else 0) &&
    (List.range 23).foldl (fun acc (i : Nat) => acc + (24 - 2 * ((i : Int) + 1)) * colSumTw2 line p (i + 1)) 0 == 0

end ThetaLaws
