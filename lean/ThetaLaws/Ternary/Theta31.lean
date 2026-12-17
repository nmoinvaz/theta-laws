/-!
# Law (31), second line: `twists-28.md`, Step 1

The identity of theta products behind the second line of (31), recomputed to `q^400` on truncated `q`-series.
A series to `q^N` is a dense list of `N + 1` integer coefficients. Every theta factor here is sparse, nonzero
only at `t x²`, so a product is built one theta factor at a time, by shifted additions.
-/

namespace ThetaLaws.Ternary

/-- the zero series to `q^N` -/
def zeros (N : Nat) : List Int := List.replicate (N + 1) 0

/-- the sum of two series to `q^N` -/
def addL (A B : List Int) : List Int := List.zipWith (· + ·) A B

/-- `c` times a series -/
def smulL (c : Int) (A : List Int) : List Int := A.map (c * ·)

/-- `q^k` times a series, truncated to `q^N` -/
def shiftL (k N : Nat) (A : List Int) : List Int := (List.replicate k 0 ++ A).take (N + 1)

/-- a sparse series: a list of (exponent, coefficient) -/
abbrev Sparse := List (Nat × Int)

/-- a dense series times a sparse one, to `q^N` -/
def mulS (N : Nat) (A : List Int) (S : Sparse) : List Int :=
  S.foldl (fun acc kc => addL acc (smulL kc.2 (shiftL kc.1 N A))) (zeros N)

/-- `θ_t = Σ_{x ∈ ℤ} q^{t x²}` to `q^N`, as a sparse series -/
def th (t N : Nat) : Sparse :=
  (0, 1) :: ((List.range (N + 1)).filter (fun x => 0 < x && t * x * x ≤ N)).map (fun x => (t * x * x, 2))

/-- a linear combination of sparse series -/
def lin (S : List (Int × Sparse)) : Sparse := S.flatMap fun cs => cs.2.map fun kc => (kc.1, cs.1 * kc.2)

/-- the series `1` to `q^N` -/
def oneL (N : Nat) : List Int := 1 :: List.replicate N 0

/-- the product of three sparse series, to `q^N` -/
def prod3 (N : Nat) (A B C : Sparse) : List Int := mulS N (mulS N (mulS N (oneL N) A) B) C

/-- `r(n)` of `a x² + b y² + c z²` for `n ≤ N`: the coefficients of `θ_a θ_b θ_c` -/
def count (a b c N : Nat) : List Int := prod3 N (th a N) (th b N) (th c N)

/-- the left side, `(θ₂ - θ₁₈) θ₆ θ₁₂ - 3 (θ₂ - θ₁₈) θ₃₆ θ₁₈` -/
def lhs31 (N : Nat) : List Int :=
  let L1 := lin [(1, th 2 N), (-1, th 18 N)]
  addL (prod3 N L1 (th 6 N) (th 12 N)) (smulL (-3) (prod3 N L1 (th 36 N) (th 18 N)))

/-- the right side, `e (e θ₃₆ + o (θ₉ - θ₃₆)) - θ₃₆ (e² + o²)`, with `e = θ₄ - θ₃₆` and
`o = θ₁ - θ₄ - θ₉ + θ₃₆` -/
def rhs31 (N : Nat) : List Int :=
  let e := lin [(1, th 4 N), (-1, th 36 N)]
  let o := lin [(1, th 1 N), (-1, th 4 N), (-1, th 9 N), (1, th 36 N)]
  let z1 := lin [(1, th 9 N), (-1, th 36 N)]
  addL (addL (prod3 N e e (th 36 N)) (prod3 N e o z1))
    (smulL (-1) (addL (prod3 N (th 36 N) e e) (prod3 N (th 36 N) o o)))

/-- `Σ_{m ≡ 1 (3)} (J'(m) - 3K'(m)) q^{2m}` to `q^N`, with `J'` and `K'` counted by `x² + 3y² + 6z²` and
`x² + 2y² + 9z²` -/
def wantL (N : Nat) : List Int :=
  let rJ := count 1 3 6 N
  let rK := count 1 2 9 N
  (List.range (N + 1)).map fun n => if n % 6 = 2 then rJ.getD (n / 2) 0 - 3 * rK.getD (n / 2) 0 else 0

/-- `Σ_{n ≡ 2 (6)} (J(n) - I(n)) qⁿ` to `q^N`, with `J` and `I` counted by `x² + 4y² + 9z²` and `x² + y² + 36z²` -/
def wantR (N : Nat) : List Int :=
  let rJ := count 1 4 9 N
  let rI := count 1 1 36 N
  (List.range (N + 1)).map fun n => if n % 6 = 2 then rJ.getD n 0 - rI.getD n 0 else 0

/-! ## The checks of part 1 of `check28.py` -/

/-- **Step 1, to `q^400`**: the two sides agree to `q^400`, past the Sturm bound 36 -/
theorem step1_sides_400 : lhs31 400 = rhs31 400 := by decide +kernel

/-- **Step 1, the left side read as counts**, to `q^400` -/
theorem step1_left_400 : lhs31 400 = wantL 400 := by decide +kernel

/-- **Step 1, the right side read as counts**, to `q^400` -/
theorem step1_right_400 : rhs31 400 = wantR 400 := by decide +kernel

/-- the two sides agree to the Sturm bound -/
theorem step1_sides_36 : lhs31 36 = rhs31 36 := by decide +kernel

/-! ## The cited theorems -/

/-- **Shimura and Sturm.** `θ_t ∈ M_{1/2}(4t, (t/·))` (Shimura, Ann. of Math. 97 (1973), Proposition 2.2,
[doi:10.2307/1970831](https://doi.org/10.2307/1970831)); in every product of `lhs31` and `rhs31` the three indices
multiply to a square, so both sides lie in `M_{3/2}(144)` with trivial character; and Sturm's theorem (Sturm,
*On the congruence of modular forms*, LNM 1240 (1987), Theorem 1) with bound `(3/2)·288/12 = 36` makes forms that agree
to `q^36` equal. Read on the truncations: agreement to `q^36` gives agreement to every `q^N`. -/
def Sturm31 : Prop := lhs31 36 = rhs31 36 → ∀ N, lhs31 N = rhs31 N

/-- **The four bullets of Step 1 at every `N`**: the theta products are the restricted counts. They are elementary
congruences mod 2 and 3, but are entered here as a hypothesis, checked only to `q^400` by `step1_left_400` and
`step1_right_400`. -/
def Reading31 : Prop := ∀ N, lhs31 N = wantL N ∧ rhs31 N = wantR N

theorem getD_want {N n : Nat} {f : Nat → Int} (h : n ≤ N) :
    ((List.range (N + 1)).map f).getD n 0 = f n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl

/-- **The second line of (31), the identity behind it**: `J'(m) - 3K'(m) = J(2m) - I(2m)` at every
`m ≡ 1 (mod 3)`, with each count the coefficient of a product of three theta series. -/
theorem law31_identity (hS : Sturm31) (hR : Reading31) {m : Nat} (hm : m % 3 = 1) :
    (count 1 3 6 (2 * m)).getD m 0 - 3 * (count 1 2 9 (2 * m)).getD m 0 =
      (count 1 4 9 (2 * m)).getD (2 * m) 0 - (count 1 1 36 (2 * m)).getD (2 * m) 0 := by
  have h := hS step1_sides_36 (2 * m)
  rw [(hR _).1, (hR _).2] at h
  have := congrArg (fun l => l.getD (2 * m) 0) h
  simp only [wantL, wantR] at this
  rw [getD_want (Nat.le_refl _), getD_want (Nat.le_refl _)] at this
  simpa [show 2 * m % 6 = 2 by omega, show 2 * m / 2 = m by omega] using this

end ThetaLaws.Ternary
