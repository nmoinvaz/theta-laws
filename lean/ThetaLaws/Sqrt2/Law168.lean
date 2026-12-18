import ThetaLaws.Eta27

/-!
# Laws (168) and (169): `proofs/sqrt-2-congruences.md`, "## Law (168)" and "## Law (169)"

`∂ʳ f(√−2) = q_r(1) G(√−2)ʳ f(√−2)` for `f = θ₄` (`δ = 0`, weight `1/2`) and `f = η³` (`δ = 1`, weight `3/2`), with
`q₀ = 1`, `q₋₁ = 0` and `q_{r+1} = 4(2y² − 1) q_r' − (4r + 1 − 2δ) y q_r − 2r(2r − 1 + 2δ) y² q_{r−1}`. Core Lean only.

The setting is that of `ThetaLaws/Eta27.lean`: modular forms are elements of a commutative ring with a derivation
`D = q d/dq`, weights are doubled, `κ = 1 + 2δ`, and `𝒟^[r]` is `DiffRing.dd`, built from `P = φ/24`. Here
`φ = E₂ − (θ₂⁴ + θ₃⁴)/4`, `y = (θ₂⁴ + θ₃⁴)/(√2 θ₄⁴)` and `G = θ₄⁴/(16√2)`.

## Formalized, by step of the proof

* `dd_eq`: `𝒟^[r] f = q_r(y) Gʳ f` at every `r`, from one application of `𝒟` in `step_one`.
* `Law168.at_root`: where `φ* = 0` and `y = 1`, `∂ʳ f = q_r(1) Gʳ f`, through Eta27's `zagier` (Zagier's formula
  for any `P`).
* `table`: the recursion gives `q_r(1)` of `results/sqrt2_recursion.txt` for `r ≤ 7` (`δ = 0`) and `r ≤ 6` (`δ = 1`).
* `za_closed` and `par_zero`: Zagier's coefficients are `C(n, r)(κ + 2r)(κ + 2r + 2)⋯(κ + 2n − 2)`, so for `r < n`
  each has the factor `κ + 2n − 2`, and `Dⁿ f = 𝒟^[n] f + (κ + 2n − 2) X`. At `κ = 3` and `n = (p − 1)/2` the factor
  is `p`: the first step of the proof of (169).
* `law168_consistent`: the hypotheses hold in `ℤ` with the zero derivation.

## Hypotheses, the fields of `Law168`

* `Dy`, `DG`, `Df`: Jacobi's derivatives of `θ₂`, `θ₃`, `θ₄` and `θ₂⁴ + θ₄⁴ = θ₃⁴`.
* `Q`: `(φ² − 12Dφ)/288 = 2y²G²`, from Ramanujan's `12 DE₂ = E₂² − E₄` and `E₄ = θ₂⁸ + θ₂⁴θ₄⁴ + θ₄⁸`.
* `DY`: `D(1/y) = 1/(4πy²)`.
* `y0`, `S0`: `y(√−2) = 1`, from the singular modulus `k₂ = √2 − 1`, and `E₂*(√−2) = (θ₂⁴ + θ₃⁴)(√−2)/4`, from
  `τ ↦ −2/τ` and `2E₂(2τ) − E₂(τ) = θ₂(2τ)⁴ + θ₃(2τ)⁴`.

`proofs/sqrt-2/recursion168.py` checks these identities numerically and symbolically.
-/

namespace ThetaLaws.Sqrt2.Law168

open ThetaLaws.Eta27

/-! ## The recursion -/

/-- the coefficient of `yʲ` in `4(2y² − 1) x' − (4n + 1 − 2δ) y x − 2n(2n − 1 + 2δ) y² z` -/
def step (δ : Int) (n : Nat) (x z : Nat → Int) (j : Nat) : Int :=
  (if 1 ≤ j then (8 * ((j : Int) - 1) - (4 * (n : Int) + 1 - 2 * δ)) * x (j - 1) else 0) -
    4 * (((j : Int) + 1) * x (j + 1)) - (if 2 ≤ j then 2 * (n : Int) * (2 * n - 1 + 2 * δ) * z (j - 2) else 0)

/-- `(q_n, q_{n+1})`, with `q₋₁ = 0` -/
def pair (δ : Int) : Nat → (Nat → Int) × (Nat → Int)
  | 0 => (b0, step δ 0 b0 fun _ => 0)
  | n + 1 => ((pair δ n).2, step δ (n + 1) (pair δ n).2 (pair δ n).1)

/-- `q_n` as its coefficients in `y` -/
def qs (δ : Int) (n : Nat) : Nat → Int := (pair δ n).1

theorem qs_zero (δ : Int) : qs δ 0 = b0 := rfl

theorem qs_one (δ : Int) : qs δ 1 = step δ 0 b0 (fun _ => 0) := rfl

theorem qs_succ_succ (δ : Int) (n : Nat) : qs δ (n + 2) = step δ (n + 1) (qs δ (n + 1)) (qs δ n) := rfl

/-- `step` raises the degree by at most 1 -/
theorem step_deg {δ : Int} {n M : Nat} {x z : Nat → Int} (hx : ∀ j, M + 1 ≤ j → x j = 0)
    (hz : ∀ j, M ≤ j → z j = 0) : ∀ j, M + 2 ≤ j → step δ n x z j = 0 := by
  intro j hj
  unfold step
  rw [ite_eq_left (by omega), ite_eq_left (by omega), hx (j - 1) (by omega), hx (j + 1) (by omega),
    hz (j - 2) (by omega)]
  simp

/-- `q_n` has degree at most `n` -/
theorem qs_deg (δ : Int) (n : Nat) :
    (∀ j, n + 1 ≤ j → qs δ n j = 0) ∧ ∀ j, n + 2 ≤ j → qs δ (n + 1) j = 0 := by
  induction n with
  | zero =>
    have h0 : ∀ j, 1 ≤ j → b0 j = 0 := fun j hj => by unfold b0; rw [ite_eq_right (by omega)]
    exact ⟨h0, step_deg h0 (fun _ _ => rfl)⟩
  | succ n ih =>
    exact ⟨ih.2, fun j hj => by rw [qs_succ_succ]; exact step_deg ih.2 ih.1 j (by omega)⟩

/-! ## Step 2: `𝒟^[n] f = q_n(y) Gⁿ f` -/

section dd

variable {A : DiffRing}

/-- the polynomial of the recursion, evaluated -/
theorem ev_step (t : A.R) (δ : Int) (n M : Nat) (x z : Nat → Int) (hx : ∀ j, M + 1 ≤ j → x j = 0) :
    ev t (M + 2) (step δ n x z) = 4 * (2 * t ^ 2 - 1) * ev t M (dx x) -
      ((4 * (n : Int) + 1 - 2 * δ : Int) : A.R) * t * ev t (M + 1) x -
      ((2 * (n : Int) * (2 * n - 1 + 2 * δ) : Int) : A.R) * t ^ 2 * ev t M z := by
  let u : Nat → Int := fun i => 8 * ((i : Int) * x i) - (4 * (n : Int) + 1 - 2 * δ) * x i
  let w : Nat → Int := fun i => 2 * (n : Int) * (2 * n - 1 + 2 * δ) * z i
  have hsplit : step δ n x z = fun j => ((if 1 ≤ j then u (j - 1) else 0) - 4 * dx x j) -
      (if 2 ≤ j then w (j - 2) else 0) := by
    funext j
    unfold step dx
    have hj : ((j - 1 : Nat) : Int) = (j : Int) - 1 ∨ j = 0 := by omega
    by_cases h2 : 2 ≤ j
    · simp only [h2, show 1 ≤ j by omega, ↓reduceIte, u, w]
      rcases hj with hj | hj
      · rw [hj]; grind
      · omega
    · by_cases h1 : 1 ≤ j
      · simp only [h2, h1, ↓reduceIte, u]
        rcases hj with hj | hj
        · rw [hj]; grind
        · omega
      · simp only [h2, h1, ↓reduceIte]
  have hdx : ∀ j, M ≤ j → dx x j = 0 := fun j hj => by unfold dx; rw [hx (j + 1) (by omega)]; simp
  have e1 : ev t (M + 2) (dx x) = ev t M (dx x) := ev_ext t hdx (M + 2) (by omega)
  have e2 : ev t (M + 2) (fun j => if 1 ≤ j then u (j - 1) else 0) = t * ev t (M + 1) u := by
    rw [show M + 2 = (M + 1) + 1 by omega, ev_shift, Lean.Grind.Semiring.pow_one]
  have e3 : ev t (M + 2) (fun j => if 2 ≤ j then w (j - 2) else 0) = t ^ 2 * ev t M w := ev_shift t 2 w M
  have eu : ev t (M + 1) u = 8 * (t * ev t M (dx x)) - ((4 * (n : Int) + 1 - 2 * δ : Int) : A.R) * ev t (M + 1) x := by
    have h := ev_sub t (M + 1) (fun i => 8 * ((i : Int) * x i)) (fun i => (4 * (n : Int) + 1 - 2 * δ) * x i)
    simp only [u]
    rw [h, ev_cmul, ev_cmul, ev_tdx, show ((8 : Int) : A.R) = 8 from Lean.Grind.Ring.intCast_ofNat 8]
  have ew : ev t M w = ((2 * (n : Int) * (2 * n - 1 + 2 * δ) : Int) : A.R) * ev t M z := ev_cmul _ _ _ _
  have e4 : ev t (M + 2) (fun j => 4 * dx x j) = 4 * ev t M (dx x) := by
    rw [ev_cmul, e1, show ((4 : Int) : A.R) = 4 from Lean.Grind.Ring.intCast_ofNat 4]
  rw [hsplit, ev_sub, ev_sub, e2, e3, e4, eu, ew]
  grind

/-- `D(Gᵐ)`, from `DG = 4PG − 4yG²` -/
theorem D_powG (y G P : A.R) (hDG : A.D G - 4 * P * G = -4 * y * G ^ 2) (m : Nat) :
    A.D (G ^ m) = (m : A.R) * G ^ m * (4 * P - 4 * y * G) := by
  induction m with
  | zero => rw [Lean.Grind.Semiring.pow_zero, A.D_one, Lean.Grind.Semiring.natCast_zero]; grind
  | succ m ih =>
    rw [Lean.Grind.Semiring.pow_succ, A.D_mul, ih, Lean.Grind.Semiring.natCast_succ, eq_add_of_sub_eq hDG]
    grind

/-- one application of `𝒟` on weight `κ/2 + 2m`, `κ = 1 + 2δ` -/
theorem step_one (δ : Int) (y G f P X X' : A.R) (hDG : A.D G - 4 * P * G = -4 * y * G ^ 2)
    (hDf : A.D f - ((1 + 2 * δ : Int) : A.R) * P * f = ((2 * δ - 1 : Int) : A.R) * y * G * f)
    (hDy : A.D y = 4 * (2 * y ^ 2 - 1) * G) (hX : A.D X = X' * A.D y) (m : Nat) :
    A.D (X * G ^ m * f) - ((1 + 2 * δ + 4 * (m : Int) : Int) : A.R) * P * (X * G ^ m * f) =
      (4 * (2 * y ^ 2 - 1) * X' - ((4 * (m : Int) + 1 - 2 * δ : Int) : A.R) * y * X) * G ^ (m + 1) * f := by
  rw [A.D_mul, A.D_mul, hX, hDy, D_powG y G P hDG m, eq_add_of_sub_eq hDf]
  simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.Ring.intCast_sub, Lean.Grind.Semiring.pow_succ]
  grind

/-- **Step 2**: `𝒟^[n] f = q_n(y) Gⁿ f` on weight `1/2 + δ` -/
theorem dd_eq (δ : Int) (y G f P : A.R) (hDy : A.D y = 4 * (2 * y ^ 2 - 1) * G)
    (hDG : A.D G - 4 * P * G = -4 * y * G ^ 2)
    (hDf : A.D f - ((1 + 2 * δ : Int) : A.R) * P * f = ((2 * δ - 1 : Int) : A.R) * y * G * f)
    (hQ : A.Qf P = 2 * y ^ 2 * G ^ 2) (n : Nat) :
    A.dd (1 + 2 * δ) P f n = ev y (n + 1) (qs δ n) * G ^ n * f := by
  have hd := qs_deg δ
  have ev1 : ev y 1 b0 = 1 := by
    show 0 + ((b0 0 : Int) : A.R) * y ^ 0 = 1
    rw [show b0 0 = 1 by decide, Lean.Grind.Ring.intCast_one, Lean.Grind.Semiring.pow_zero]; grind
  suffices h : A.dd (1 + 2 * δ) P f n = ev y (n + 1) (qs δ n) * G ^ n * f ∧
      A.dd (1 + 2 * δ) P f (n + 1) = ev y (n + 1 + 1) (qs δ (n + 1)) * G ^ (n + 1) * f from h.1
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · show f = ev y 1 b0 * G ^ 0 * f
      rw [ev1, Lean.Grind.Semiring.pow_zero]; grind
    · show A.D f - ((1 + 2 * δ : Int) : A.R) * P * f = ev y (0 + 2) (step δ 0 b0 fun _ => 0) * G ^ 1 * f
      have hb : ∀ j, 0 + 1 ≤ j → b0 j = 0 := fun j hj => by unfold b0; rw [ite_eq_right (by omega)]
      rw [hDf, ev_step y δ 0 0 b0 (fun _ => 0) hb, ev1]
      simp only [Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.zero_add, Lean.Grind.Ring.intCast_zero]
      have h0 : ev y 0 (dx b0) = 0 := rfl
      have h0' : ev y 0 (fun _ => 0) = 0 := rfl
      rw [h0, h0', Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul,
        Lean.Grind.Ring.intCast_one, show ((2 : Int) : A.R) = 2 from Lean.Grind.Ring.intCast_ofNat 2,
        Lean.Grind.Semiring.pow_one]
      grind
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hx : ∀ j, n + 1 + 1 ≤ j → qs δ (n + 1) j = 0 := (hd n).2
    have e := step_one δ y G f P (ev y (n + 1 + 1) (qs δ (n + 1))) (ev y (n + 1) (dx (qs δ (n + 1)))) hDG hDf hDy
      (D_poly y (n + 1) _ (hx _ (by omega))) (n + 1)
    have es := ev_step y δ (n + 1) (n + 1) (qs δ (n + 1)) (qs δ n) hx
    show A.D (A.dd (1 + 2 * δ) P f (n + 1)) -
        ((1 + 2 * δ + 4 * ((n + 1 : Nat) : Int) : Int) : A.R) * P * A.dd (1 + 2 * δ) P f (n + 1) -
        ((((n + 1 : Nat) : Int) * (1 + 2 * δ + 2 * (n : Int)) : Int) : A.R) * A.Qf P * A.dd (1 + 2 * δ) P f n = _
    rw [ih.1, ih.2, hQ, e, show n + 1 + 1 + 1 = (n + 1) + 2 by omega, qs_succ_succ, es]
    simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub,
      Lean.Grind.Ring.intCast_natCast, Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.pow_succ]
    grind

end dd

/-! ## Step 4: the value at `√−2` -/

/-- `Σ_{j < N} x j` -/
def isum (x : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => isum x N + x N

/-- a polynomial at `y = 1` -/
theorem map_ev_one {A : DiffRing} (V : Value A) (t : A.R) (ht : V.φ t = 1) (x : Nat → Int) (N : Nat) :
    V.φ (ev t N x) = (isum x N : V.K) := by
  induction N with
  | zero =>
    show V.φ 0 = ((0 : Int) : V.K)
    rw [V.map_zero, Lean.Grind.Ring.intCast_zero]
  | succ N ih =>
    rw [ev_succ, V.map_add, ih, V.map_mul, V.map_intCast, V.map_pow, ht, one_pow]
    show _ = ((isum x N + x N : Int) : V.K)
    rw [Lean.Grind.Ring.intCast_add]; grind

/-- The hypotheses of `proofs/sqrt-2-congruences.md`, "## Law (168)": Jacobi's derivatives, Ramanujan's equation,
and the values at `√−2`. `κ = 1 + 2δ` doubles the weight; `P = φ/24`, `Y = 1/(8πy)`, so that `P − Y = φ*/24`. -/
structure Law168 (A : DiffRing) extends Value A where
  /-- `0` for `θ₄`, `1` for `η³` -/
  δ : Int
  /-- `y = (θ₂⁴ + θ₃⁴)/(√2 θ₄⁴)` -/
  y : A.R
  /-- `G = θ₄⁴/(16√2)` -/
  G : A.R
  /-- `θ₄` or `η³` -/
  f : A.R
  /-- `P = (E₂ − (θ₂⁴ + θ₃⁴)/4)/24` -/
  P : A.R
  /-- `Y = 1/(8πy)` -/
  Y : A.R
  /-- `Dy = 4(2y² − 1)G`, from `Da = θ₄⁴ a(a + 1)/2` with `a = θ₂⁴/θ₄⁴` -/
  Dy : A.D y = 4 * (2 * y ^ 2 - 1) * G
  /-- `𝒟G = −4yG²`, from `D log θ₄ = (E₂ − 2θ₂⁴ − θ₄⁴)/24` -/
  DG : A.D G - 4 * P * G = -4 * y * G ^ 2
  /-- `𝒟f = (2δ − 1) yG f`, from Jacobi's `D log θᵢ` -/
  Df : A.D f - ((1 + 2 * δ : Int) : A.R) * P * f = ((2 * δ - 1 : Int) : A.R) * y * G * f
  /-- `(φ² − 12Dφ)/288 = 2y²G²`, from Ramanujan's `12 DE₂ = E₂² − E₄` -/
  Q : A.Qf P = 2 * y ^ 2 * G ^ 2
  /-- `D(1/y) = 1/(4πy²)` -/
  DY : A.D Y = 2 * Y ^ 2
  /-- `y(√−2) = 1`, from `k₂ = √2 − 1` -/
  y0 : φ y = 1
  /-- `E₂*(√−2) = (θ₂⁴ + θ₃⁴)(√−2)/4` -/
  S0 : φ (P - Y) = 0

/-- **(168)**: `∂ⁿ f(√−2) = q_n(1) G(√−2)ⁿ f(√−2)` -/
theorem Law168.at_root {A : DiffRing} (H : Law168 A) (n : Nat) :
    H.φ (A.par (1 + 2 * H.δ) H.Y H.f n) = (isum (qs H.δ n) (n + 1) : H.K) * H.φ H.G ^ n * H.φ H.f := by
  rw [H.toValue.map_par _ H.P H.Y _ H.DY H.S0 n, dd_eq H.δ H.y H.G H.f H.P H.Dy H.DG H.Df H.Q n, H.map_mul,
    H.map_mul, map_ev_one H.toValue H.y H.y0, H.toValue.map_pow]

/-- `q_r(1)`, the values `m_{1,j}` of `results/sqrt2_recursion.txt` at `j = 2r + δ ≤ 14` -/
theorem table : (List.range 8).map (fun n => isum (qs 0 n) (n + 1)) = [1, -1, -1, -19, 17, 215, 1007, -27307] ∧
    (List.range 7).map (fun n => isum (qs 1 n) (n + 1)) = [1, 1, -5, 7, -71, -1535, -1469] := by
  decide

/-! ## Zagier's coefficients, and the factor `p` of (169) -/

/-- `C(n, r)`, by Pascal's rule -/
def bin : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => bin n r + bin n (r + 1)

theorem bin_above : ∀ n r, n < r → bin n r = 0 := by
  intro n
  induction n with
  | zero => intro r hr; cases r with | zero => omega | succ r => rfl
  | succ n ih =>
    intro r hr
    cases r with
    | zero => omega
    | succ r => simp only [bin]; rw [ih r (by omega), ih (r + 1) (by omega)]; rfl

/-- `(r + 1) C(n, r + 1) = (n − r) C(n, r)` -/
theorem bin_rel : ∀ n r : Nat, ((r : Int) + 1) * bin n (r + 1) = ((n : Int) - r) * bin n r := by
  intro n
  induction n with
  | zero =>
    intro r
    cases r with
    | zero => simp [bin]
    | succ r => simp [bin]
  | succ n ih =>
    intro r
    cases r with
    | zero =>
      have h := ih 0
      simp only [bin] at h ⊢
      push_cast at h ⊢
      grind
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      simp only [bin]
      push_cast at h1 h2 ⊢
      grind

/-- `(κ + 2r)(κ + 2r + 2)⋯`, with `m` factors -/
def rise (κ : Int) (r : Nat) : Nat → Int
  | 0 => 1
  | m + 1 => rise κ r m * (κ + 2 * ((r + m : Nat) : Int))

theorem rise_front (κ : Int) (r m : Nat) : rise κ r (m + 1) = (κ + 2 * (r : Int)) * rise κ (r + 1) m := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    rw [rise, ih, rise, show r + (m + 1) = r + 1 + m by omega]
    grind

/-- `a(n, r) = C(n, r)(κ + 2r)(κ + 2r + 2)⋯(κ + 2n − 2)` -/
theorem za_closed (κ : Int) (n : Nat) : ∀ r, za κ n r = bin n r * rise κ r (n - r) := by
  induction n with
  | zero =>
    intro r
    cases r with
    | zero => rfl
    | succ r => simp [za, bin]
  | succ n ih =>
    intro r
    cases r with
    | zero =>
      simp only [za, bin, ih 0, Nat.sub_zero, rise]
      push_cast
      grind
    | succ r =>
      by_cases hr : r < n
      · obtain ⟨m, rfl⟩ : ∃ m, n = r + 1 + m := ⟨n - r - 1, by omega⟩
        have hb := bin_rel (r + 1 + m) r
        simp only [za, bin]
        rw [ih r, ih (r + 1), show r + 1 + m + 1 - (r + 1) = m + 1 by omega, show r + 1 + m - r = m + 1 by omega,
          show r + 1 + m - (r + 1) = m by omega, rise_front, rise]
        push_cast at hb ⊢
        rw [show r + 1 + m = r + 1 + m from rfl] at hb
        grind
      · by_cases he : r = n
        · subst he
          simp only [za]
          rw [ih r, ih (r + 1), bin_above r (r + 1) (by omega), Nat.sub_self, show r + 1 - (r + 1) = 0 by omega]
          simp only [bin, rise]
          rw [bin_above r (r + 1) (by omega)]
          have : bin r r = 1 := by
            have h := ih r
            rw [za_top, Nat.sub_self] at h
            simp only [rise] at h
            omega
          rw [this]
          omega
        · rw [za_above κ (n + 1) (r + 1) (by omega), bin_above (n + 1) (r + 1) (by omega)]
          omega

/-- for `r < n`, `a(n, r)` has the factor `κ + 2n − 2` -/
theorem za_factor (κ : Int) (n r : Nat) (h : r < n) :
    za κ n r = (κ + 2 * ((n - 1 : Nat) : Int)) * (bin n r * rise κ r (n - r - 1)) := by
  rw [za_closed, show n - r = (n - r - 1) + 1 by omega, rise, show r + (n - r - 1) = n - 1 by omega]
  grind

/-- **(169), first step**: `Dⁿ f = 𝒟^[n] f + (κ + 2n − 2) X`, with `X` built from `P` and the `𝒟^[r] f`, `r < n`. At
`κ = 3` and `n = (p − 1)/2` the factor is `p`. -/
theorem par_zero {A : DiffRing} (κ : Int) (P f : A.R) (n : Nat) (hn : 1 ≤ n) :
    A.par κ 0 f n = A.dd κ P f n + ((κ + 2 * ((n - 1 : Nat) : Int) : Int) : A.R) *
      sumR (fun r => ((bin n r * rise κ r (n - r - 1) : Int) : A.R) * P ^ (n - r) * A.dd κ P f r) n := by
  have hY : A.D (0 : A.R) = 2 * (0 : A.R) ^ 2 := by rw [A.D_zero]; grind
  rw [zagier κ P 0 f hY n, sumR, za_top, Nat.sub_self, Lean.Grind.Semiring.pow_zero, Lean.Grind.Ring.intCast_one,
    ← sumR_mul]
  have e : sumR (fun r => ((za κ n r : Int) : A.R) * (P - 0) ^ (n - r) * A.dd κ P f r) n =
      sumR (fun r => ((κ + 2 * ((n - 1 : Nat) : Int) : Int) : A.R) *
        (((bin n r * rise κ r (n - r - 1) : Int) : A.R) * P ^ (n - r) * A.dd κ P f r)) n := by
    apply sumR_congr
    intro r hr
    rw [za_factor κ n r hr, Lean.Grind.Ring.intCast_mul, show P - 0 = P by grind]
    grind
  rw [e]
  have := hn
  grind

/-! ## The hypotheses hold together -/

/-- the hypotheses of (168) in `ℤ` with the zero derivation, `y = 1`, `G = P = Y = 0` and `f = 1` -/
def law168Model : Law168 zeroRing where
  K := Int
  φ := fun x => x
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_intCast := fun _ => rfl
  δ := 0
  y := (1 : Int)
  G := (0 : Int)
  f := (1 : Int)
  P := (0 : Int)
  Y := (0 : Int)
  Dy := by decide
  DG := by decide
  Df := by decide
  Q := by decide
  DY := by decide
  y0 := rfl
  S0 := by decide

theorem law168_consistent : ∃ A : DiffRing, Nonempty (Law168 A) := ⟨zeroRing, ⟨law168Model⟩⟩

end ThetaLaws.Sqrt2.Law168
