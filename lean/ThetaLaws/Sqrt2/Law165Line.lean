import ThetaLaws.Sqrt2.Law158Line

/-!
# The `L` lines of (159), (163)–(165) and (168)

`proofs/sqrt-2-lines.md`, "## The L lines of (159), (163)–(165) and (168)". `ϑ^{(j)} = ∂^r ϑ₀` with `j = 2r + δ`
and `ϑ₀` of weight `κ = 1/2 + δ`. The Poisson step of (158) runs with the weights of `∂^r` at `k` and `l`, which are
Hermite functions, and Groenewold's formula for their ambiguity function gives `2^j j! L_j(πN(γ)y/2)` per term,
the coefficient of `y^j ∂^j G`.

* `maass_laguerre`: the coefficients of `∂^r e(Aw)` from the recursion
  `∂_κ(u^e A^i) = A^{i+1} u^e + (e - κ) A^i u^{e+1}`, `u = (4πv)⁻¹`, are those of `r! (-u)^r L_r^{(κ-1)}(A/u)`:
  `(-1)^{r-i} C(r, i) ∏_{t=i}^{r-1} (t + κ)`, at `κ = 1/2, 1, 3/2` and `r ≤ 12`, scaled by `2^{r-i}`.
* `hermite_even`, `hermite_odd`: `H_{2r}(x) = (-1)^r 4^r r! L_r^{(-1/2)}(x²)` and
  `H_{2r+1}(x) = (-1)^r 2·4^r r! x L_r^{(1/2)}(x²)`, coefficient by coefficient, for `r ≤ 10`.
* `moment_r1`: the case `j = 2` by hand: the Gaussian moments `E[L²] = Q + c`, `E[L⁴] = Q² + 6Qc + 3c²` turn the
  weight `(L² - P)² - c(2L² + 2P) + c²` into `(Q - P)² + 4c(Q - P) + 2c²`, a polynomial in `Q - P = -A N(α)`.
* `exponent_line`, `exponent_168`: `5j/2 + 2r - 3/4 = (14j - 3)/4 - δ` and
  `(14j - 3)/4 - (9j - 3δ)/2 - δ = -j - (3 - 2δ)/4`, times 4.

Hecke's continuation and its commuting with the raising operator, Poisson summation, Groenewold's formula, and the
values of `ϑ^{(j)}_1` from (168) stay hypotheses.
-/

namespace ThetaLaws.Sqrt2

/-- `C(r, i)` by Pascal's rule -/
def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, i + 1 => binom r i + binom r (i + 1)

/-- `∏_{t=i}^{r-1} (2t + K)` -/
def prodOdd (K : Int) (i r : Nat) : Int := ((List.range (r - i)).map fun t => 2 * ((i + t : Nat) : Int) + K).foldl
  (· * ·) 1

/-- the coefficients `c_i` of `A^i u^{r-i}` in `∂^r e(Aw)`, times `2^{r-i}`, at `κ = K/2` -/
def maassCoef (K : Int) : Nat → List Int
  | 0 => [1]
  | s + 1 =>
    let old := maassCoef K s
    (List.range (s + 2)).map fun i =>
      (if i = 0 then 0 else old.getD (i - 1) 0) + (2 * ((s - i : Nat) : Int) - K - 4 * s) * old.getD i 0

/-- the closed form `(-1)^{r-i} C(r, i) ∏_{t=i}^{r-1} (2t + K)` -/
def laguerreCoef (K : Int) (r : Nat) : List Int :=
  (List.range (r + 1)).map fun i => (-1) ^ (r - i) * binom r i * prodOdd K i r

/-- **The Maass derivative is a Laguerre polynomial**, at `κ = 1/2, 1, 3/2` and `r ≤ 12`. -/
theorem maass_laguerre : (List.range 13).all (fun r => [1, 2, 3].all fun K =>
    maassCoef K r == laguerreCoef K r) = true := by decide +kernel

/-- the physicists' Hermite polynomials, as coefficient lists -/
def hermite : Nat → List Int
  | 0 => [1]
  | 1 => [0, 2]
  | n + 2 =>
    let a := hermite (n + 1)
    let b := hermite n
    (List.range (n + 3)).map fun i => 2 * (if i = 0 then 0 else a.getD (i - 1) 0) - 2 * (n + 1) * b.getD i 0

/-- `(-1)^{r+i} 2^{r+i} C(r, i) ∏_{t=i}^{r-1} (2t + 1)` at `x^{2i}`, the closed form of `H_{2r}` -/
def hermiteEven (r : Nat) : List Int :=
  (List.range (2 * r + 1)).map fun e => if e % 2 = 1 then 0 else
    let i := e / 2
    (-1) ^ (r + i) * 2 ^ (r + i) * binom r i * prodOdd 1 i r

/-- `(-1)^{r+i} 2^{r+i+1} C(r, i) ∏_{t=i}^{r-1} (2t + 3)` at `x^{2i+1}`, the closed form of `H_{2r+1}` -/
def hermiteOdd (r : Nat) : List Int :=
  (List.range (2 * r + 2)).map fun e => if e % 2 = 0 then 0 else
    let i := e / 2
    (-1) ^ (r + i) * 2 ^ (r + i + 1) * binom r i * prodOdd 3 i r

/-- **Hermite and Laguerre.** `H_{2r}` and `H_{2r+1}` from `L_r^{(∓1/2)}`, for `r ≤ 10`. -/
theorem hermite_laguerre : (List.range 11).all (fun r =>
    hermite (2 * r) == hermiteEven r && hermite (2 * r + 1) == hermiteOdd r) = true := by decide +kernel

/-- **The case `j = 2`.** The moments of the shifted Gaussian turn the weight into a polynomial in `Q - P`. -/
theorem moment_r1 (P Q c : Int) :
    (Q * Q + 6 * Q * c + 3 * c * c) - 2 * P * (Q + c) + P * P - 2 * c * (Q + c) - 2 * c * P + c * c =
      (Q - P) * (Q - P) + 4 * c * (Q - P) + 2 * c * c := by grind

/-- **The constant of the summed identity**, times 4: `10j + 8r - 3 = 14j - 3 - 4δ` at `j = 2r + δ`. -/
theorem exponent_line (j r δ : Int) (h : j = 2 * r + δ) : 10 * j + 8 * r - 3 = 14 * j - 3 - 4 * δ := by omega

/-- **The constant of (168)**, times 4: `(14j - 3) - 2(9j - 3δ) - 4δ = -4j - (3 - 2δ)`. -/
theorem exponent_168 (j δ : Int) : (14 * j - 3) - 2 * (9 * j - 3 * δ) - 4 * δ = -4 * j - (3 - 2 * δ) := by omega

end ThetaLaws.Sqrt2
