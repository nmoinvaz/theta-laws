/-!
# Law (47): `proofs/cubic.md`, "## Law (47)"

`(−16/E₂*(τ₁))ⁿ ∂ⁿη³/η³(τ₁)` is `−2cₙ(0)` at `n ≡ 1`, `0` at `n ≡ 2` and `bₙ(0)` at `n ≡ 0 (mod 3)`, with `bₙ`
and `cₙ` from RVZ's recursion (their Theorem 3). Core Lean only.

Modular forms, nearly holomorphic ones included, are elements of a commutative ring with a derivation
`D = q d/dq`. Weights are doubled, `κ = 2k`, so every coefficient is an integer: on weight `k`, `𝒟 = D − κP` and
`∂ = D − κY`, with `P = Ψ/24` and `Y = 1/(8πy)`, so that `P − Y = Ψ*/24`. Polynomials in `t` are coefficient
functions `ℕ → ℤ`.

## Formalized, by step of the proof

* Step 2, `step2`: `𝒟^[n] (x₀(t) F_b) = xₙ(t) Gⁿ F_b` at every `n`, from one application of `𝒟` in `step2_one`.
* Step 3, `zagier`: `∂ⁿ f = Σ_r a(n, r) (Ψ*/24)^{n−r} 𝒟^[r] f` at every `n`, with `a(n, r) = C(n, r) (k + r)_{n−r} 2^{n−r}`
  given by a Pascal rule; `za_rel` is the relation that cancels the terms in `Ψ² − 12DΨ`.
* Step 4, `Value.map_par` and `Law47.at_rho`: where `Ψ* = 0` and `t = 0`, `∂ⁿ f/f = (bₙ(0) − 2cₙ(0)) Gⁿ`.
* Step 6, `seq_supp` and `branch_values`: `bₙ(0) = 0` unless `n ≡ 0` and `cₙ(0) = 0` unless `n ≡ 1 (mod 3)`, at every
  `n`; `Law47.law47_values` fixes the constant from `n = 1`.
* `Law47.law47`: the law.
* `rvz_table`: the recursion gives the values `b₃ₙ(0)` and `c₃ₙ₊₁(0)` of `results/eta27.txt` for `n ≤ 3`.
* `law47_consistent`: the hypotheses hold in `ℤ` with the zero derivation.

## Hypotheses, the fields of `Law47`

* Step 1: the derivatives of `t`, `G` and `F_b`, and `(Ψ² − 12DΨ)/144 = 8tG²`. They rest on the identities of the
  cubic theta functions, checked past Sturm's bound, and on Ramanujan's `12 DE₂ = E₂² − E₄`.
* `D(1/y) = 1/(4πy²)`, so `DY = 2Y²`.
* Step 4: `a(ρ₃) = 0` and `E₂*(ρ₃) = 0`, through a ring map to the values at `ρ₃`.
* Step 5: the Fricke involution, `f(−1/3τ) = −9(−iτ)^{3/2} η(9τ)³`, and RVZ §4, that `∂` commutes with the slash
  action.
* Step 6: `∂η³/η³ = E₂*/8`; and `η(3ρ₃) ≠ 0`, `ρ₃ + 1 ≠ 0`.
-/

namespace ThetaLaws.Eta27

/-! ## The recursion of RVZ's Theorem 3, and its residues mod 3 (Step 6) -/

/-- the coefficient of `t^j` in `(1 − 8t³) x' + (16n + 9) t² x − 4n(2n + 1) t y` -/
def step (n : Nat) (x y : Nat → Int) (j : Nat) : Int :=
  ((j : Int) + 1) * x (j + 1) + (if 2 ≤ j then (16 * (n : Int) + 9 - 8 * ((j : Int) - 2)) * x (j - 2) else 0) -
    (if 1 ≤ j then 4 * (n : Int) * (2 * n + 1) * y (j - 1) else 0)

/-- `(xₙ, xₙ₊₁)` from `x₀`, with `x₋₁ = 0` -/
def pair (x0 : Nat → Int) : Nat → (Nat → Int) × (Nat → Int)
  | 0 => (x0, step 0 x0 fun _ => 0)
  | n + 1 => ((pair x0 n).2, step (n + 1) (pair x0 n).2 (pair x0 n).1)

/-- `xₙ`: `xₙ₊₁ = (1 − 8t³) xₙ' + (16n + 9) t² xₙ − 4n(2n + 1) t xₙ₋₁` -/
def seq (x0 : Nat → Int) (n : Nat) : Nat → Int := (pair x0 n).1

theorem seq_zero (x0 : Nat → Int) : seq x0 0 = x0 := rfl

theorem seq_one (x0 : Nat → Int) : seq x0 1 = step 0 x0 (fun _ => 0) := rfl

theorem seq_succ_succ (x0 : Nat → Int) (n : Nat) : seq x0 (n + 2) = step (n + 1) (seq x0 (n + 1)) (seq x0 n) := rfl

/-- `b₀ = 1` -/
def b0 : Nat → Int := fun j => if j = 0 then 1 else 0

/-- `c₀ = t` -/
def c0 : Nat → Int := fun j => if j = 1 then 1 else 0

/-- RVZ's `bₙ(t)`, of `F_b = η(3τ)³` -/
def bn : Nat → Nat → Int := seq b0

/-- RVZ's `cₙ(t)`, of `F_c = t F_b` -/
def cn : Nat → Nat → Int := seq c0

/-- `x` has only powers `t^j` with `3 ∣ j + e` -/
def Supp (e : Nat) (x : Nat → Int) : Prop := ∀ j, x j ≠ 0 → (j + e) % 3 = 0

theorem Supp.congr {e e' : Nat} (he : e % 3 = e' % 3) {x : Nat → Int} (h : Supp e x) : Supp e' x :=
  fun j hj => by have := h j hj; omega

theorem supp_zero (e : Nat) : Supp e (fun _ => 0) := fun _ hj => absurd rfl hj

/-- the step moves the residue by one -/
theorem step_supp {n e : Nat} {x y : Nat → Int} (hx : Supp (n + e) x) (hy : Supp (n + 2 + e) y) :
    Supp (n + 1 + e) (step n x y) := by
  intro j hj
  by_cases h : (j + (n + 1 + e)) % 3 = 0
  · exact h
  · exfalso; apply hj
    have x1 : x (j + 1) = 0 := by
      by_cases hx1 : x (j + 1) = 0
      · exact hx1
      · have := hx _ hx1; omega
    have x2 : 2 ≤ j → x (j - 2) = 0 := fun hj2 => by
      by_cases hx2 : x (j - 2) = 0
      · exact hx2
      · have := hx _ hx2; omega
    have y1 : 1 ≤ j → y (j - 1) = 0 := fun hj1 => by
      by_cases hy1 : y (j - 1) = 0
      · exact hy1
      · have := hy _ hy1; omega
    unfold step
    rw [x1]
    by_cases hj2 : 2 ≤ j
    · simp [hj2, show 1 ≤ j by omega, x2 hj2, y1 (by omega)]
    · by_cases hj1 : 1 ≤ j
      · simp [hj2, hj1, y1 hj1]
      · simp [hj2, hj1]

/-- **Step 6**: if `x₀` has only `t^j` with `3 ∣ j + e`, then `xₙ` has only `t^j` with `3 ∣ j + n + e` -/
theorem seq_supp {e : Nat} {x0 : Nat → Int} (h0 : Supp e x0) (n : Nat) :
    Supp (n + e) (seq x0 n) ∧ Supp (n + 1 + e) (seq x0 (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨h0.congr (by omega), ?_⟩
    rw [seq_one]
    exact (step_supp (n := 0) (e := e) (h0.congr (by omega)) (supp_zero _)).congr (by omega)
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [seq_succ_succ]
    exact (step_supp (n := n + 1) (e := e) (ih.2.congr (by omega)) (ih.1.congr (by omega))).congr (by omega)

theorem b0_supp : Supp 0 b0 := fun j hj => by
  unfold b0 at hj; by_cases h : j = 0
  · subst h; rfl
  · simp [h] at hj

theorem c0_supp : Supp 2 c0 := fun j hj => by
  unfold c0 at hj; by_cases h : j = 1
  · subst h; rfl
  · simp [h] at hj

/-- **Step 6**: `bₙ(0) = 0` unless `n ≡ 0`, and `cₙ(0) = 0` unless `n ≡ 1 (mod 3)` -/
theorem bn_zero (n : Nat) (h : n % 3 ≠ 0) : bn n 0 = 0 := by
  by_cases hb : bn n 0 = 0
  · exact hb
  · have := (seq_supp b0_supp n).1 0 hb; omega

theorem cn_zero (n : Nat) (h : n % 3 ≠ 1) : cn n 0 = 0 := by
  by_cases hc : cn n 0 = 0
  · exact hc
  · have := (seq_supp c0_supp n).1 0 hc; omega

/-- **Step 6**, the right side of (47): `bₙ(0) − 2cₙ(0)` is `−2cₙ(0)` at `n ≡ 1`, `0` at `n ≡ 2` and `bₙ(0)` at
`n ≡ 0 (mod 3)` -/
theorem branch_values (n : Nat) :
    (n % 3 = 1 → bn n 0 - 2 * cn n 0 = -2 * cn n 0) ∧ (n % 3 = 2 → bn n 0 - 2 * cn n 0 = 0) ∧
      (n % 3 = 0 → bn n 0 - 2 * cn n 0 = bn n 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [bn_zero n (by omega)]; omega
  · rw [bn_zero n (by omega), cn_zero n (by omega)]; rfl
  · rw [cn_zero n (by omega)]; omega

/-- `c₁ = 1 + t³`, and the values `b₃ₙ(0)` and `c₃ₙ₊₁(0)` of `results/eta27.txt` for `n ≤ 3` -/
theorem rvz_table : cn 1 0 = 1 ∧ cn 1 3 = 1 ∧ (bn 0 0, bn 3 0, bn 6 0, bn 9 0) = (1, 6, -216, -119232) ∧
    (cn 1 0, cn 4 0, cn 7 0, cn 10 0) = (1, -8, 1240, -621440) := by
  decide +kernel

/-- `xₙ` has degree below `2n + 2` when `x₀` has degree below 2 -/
theorem seq_deg {x0 : Nat → Int} (h0 : ∀ j, 2 ≤ j → x0 j = 0) (n : Nat) :
    (∀ j, 2 * n + 2 ≤ j → seq x0 n j = 0) ∧ (∀ j, 2 * n + 4 ≤ j → seq x0 (n + 1) j = 0) := by
  have hs : ∀ (m : Nat) (x y : Nat → Int), (∀ j, 2 * m + 2 ≤ j → x j = 0) → (∀ j, 2 * m ≤ j → y j = 0) →
      ∀ j, 2 * m + 4 ≤ j → step m x y j = 0 := by
    intro m x y hx hy j hj
    unfold step
    simp [hx (j + 1) (by omega), hx (j - 2) (by omega), hy (j - 1) (by omega), show 2 ≤ j by omega,
      show 1 ≤ j by omega]
  induction n with
  | zero =>
    refine ⟨fun j hj => h0 j (by omega), fun j hj => ?_⟩
    rw [seq_one]
    exact hs 0 x0 _ (fun j hj => h0 j (by omega)) (fun _ _ => rfl) j (by omega)
  | succ n ih =>
    refine ⟨ih.2, fun j hj => ?_⟩
    rw [seq_succ_succ]
    exact hs (n + 1) _ _ (fun j hj => ih.2 j (by omega)) (fun j hj => ih.1 j (by omega)) j (by omega)

/-! ## A differential ring -/

/-- a commutative ring with a derivation, standing for nearly holomorphic modular forms with `D = q d/dq` -/
structure DiffRing where
  R : Type
  [ring : Lean.Grind.CommRing R]
  D : R → R
  D_add : ∀ x y, D (x + y) = D x + D y
  D_mul : ∀ x y, D (x * y) = D x * y + x * D y

attribute [instance] DiffRing.ring

instance DiffRing.instIntCast (A : DiffRing) : IntCast A.R := Lean.Grind.Ring.intCast

instance DiffRing.instNatCast (A : DiffRing) : NatCast A.R := Lean.Grind.Semiring.natCast

namespace DiffRing

variable (A : DiffRing)

theorem D_zero : A.D 0 = 0 := by
  have := A.D_add 0 0; rw [show (0 : A.R) + 0 = 0 by grind] at this; grind

theorem D_one : A.D 1 = 0 := by
  have := A.D_mul 1 1; rw [show (1 : A.R) * 1 = 1 by grind] at this; grind

theorem D_neg (x : A.R) : A.D (-x) = -A.D x := by
  have := A.D_add x (-x); rw [show x + -x = 0 by grind, A.D_zero] at this; grind

theorem D_sub (x y : A.R) : A.D (x - y) = A.D x - A.D y := by
  rw [show x - y = x + -y by grind, A.D_add, A.D_neg]; grind

theorem D_natCast (n : Nat) : A.D (n : A.R) = 0 := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.natCast_zero]; exact A.D_zero
  | succ n ih => rw [Lean.Grind.Semiring.natCast_succ, A.D_add, ih, A.D_one]; grind

theorem D_intCast (c : Int) : A.D (c : A.R) = 0 := by
  cases c with
  | ofNat n => rw [show ((Int.ofNat n : Int) : A.R) = (n : A.R) from Lean.Grind.Ring.intCast_natCast n]; exact A.D_natCast n
  | negSucc n =>
    rw [Int.negSucc_eq, Lean.Grind.Ring.intCast_negSucc, A.D_neg, A.D_add, A.D_natCast, A.D_one]; grind

theorem D_cmul (c : Int) (x : A.R) : A.D ((c : A.R) * x) = (c : A.R) * A.D x := by
  rw [A.D_mul, A.D_intCast]; grind

theorem D_pow_succ (x : A.R) (n : Nat) : A.D (x ^ (n + 1)) = ((n + 1 : Nat) : A.R) * x ^ n * A.D x := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_one, Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, A.D_mul, ih, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.natCast_succ,
      Lean.Grind.Semiring.natCast_succ]
    grind

end DiffRing

/-! ## Polynomials in `t`, evaluated -/

section ev

variable {A : DiffRing}

/-- `Σ_{j < N} f(j)` -/
def sumR (f : Nat → A.R) : Nat → A.R
  | 0 => 0
  | N + 1 => sumR f N + f N

theorem sumR_add (f g : Nat → A.R) (N : Nat) : sumR (fun j => f j + g j) N = sumR f N + sumR g N := by
  induction N with
  | zero => simp only [sumR]; grind
  | succ N ih => simp only [sumR, ih]; grind

theorem sumR_mul (c : A.R) (f : Nat → A.R) (N : Nat) : sumR (fun j => c * f j) N = c * sumR f N := by
  induction N with
  | zero => simp only [sumR]; grind
  | succ N ih => simp only [sumR, ih]; grind

theorem sumR_congr {f g : Nat → A.R} {N : Nat} (h : ∀ j, j < N → f j = g j) : sumR f N = sumR g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumR]; rw [ih fun j hj => h j (by omega), h N (by omega)]

/-- `x(t) = Σ_{j < N} xⱼ tʲ` -/
def ev (t : A.R) (N : Nat) (x : Nat → Int) : A.R := sumR (fun j => ((x j : Int) : A.R) * t ^ j) N

/-- `x'` -/
def dx (x : Nat → Int) (j : Nat) : Int := ((j : Int) + 1) * x (j + 1)

theorem ev_ext (t : A.R) {N : Nat} {x : Nat → Int} (h : ∀ j, N ≤ j → x j = 0) :
    ∀ M, N ≤ M → ev t M x = ev t N x := by
  intro M hM
  induction M with
  | zero => rw [show N = 0 by omega]
  | succ M ih =>
    by_cases hN : N = M + 1
    · rw [hN]
    · unfold ev at ih ⊢
      simp only [sumR]
      rw [ih (by omega), h M (by omega), Lean.Grind.Ring.intCast_zero]
      grind

theorem ev_add (t : A.R) (N : Nat) (x y : Nat → Int) : ev t N (fun j => x j + y j) = ev t N x + ev t N y := by
  unfold ev
  rw [← sumR_add]
  exact sumR_congr fun j _ => by rw [Lean.Grind.Ring.intCast_add]; grind

theorem ev_cmul (t : A.R) (N : Nat) (c : Int) (x : Nat → Int) : ev t N (fun j => c * x j) = (c : A.R) * ev t N x := by
  unfold ev
  rw [← sumR_mul]
  exact sumR_congr fun j _ => by rw [Lean.Grind.Ring.intCast_mul]; grind

/-- `ev` of `tᵏ z` -/
theorem ev_shift (t : A.R) (k : Nat) (z : Nat → Int) (N : Nat) :
    ev t (N + k) (fun j => if k ≤ j then z (j - k) else 0) = t ^ k * ev t N z := by
  induction N with
  | zero =>
    unfold ev
    rw [Nat.zero_add, sumR_congr (g := fun _ => 0) fun j hj => by
      dsimp only; rw [ite_eq_right (by omega), Lean.Grind.Ring.intCast_zero]; grind]
    have : ∀ M, sumR (A := A) (fun _ => 0) M = 0 := fun M => by
      induction M with
      | zero => rfl
      | succ M ih => simp only [sumR, ih]; grind
    rw [this]; simp only [sumR]; grind
  | succ N ih =>
    unfold ev at ih ⊢
    rw [show N + 1 + k = (N + k) + 1 by omega]
    simp only [sumR]
    rw [ih, ite_eq_left (by omega), show N + k - k = N by omega, Lean.Grind.Semiring.pow_add]
    grind

/-- `D x(t) = x'(t) Dt`, less the top term -/
theorem D_ev (t : A.R) (x : Nat → Int) (N : Nat) :
    A.D (ev t (N + 1) x) = ev t (N + 1) (dx x) * A.D t - (((N + 1 : Nat) : Int) * x (N + 1) : Int) * t ^ N * A.D t := by
  induction N with
  | zero =>
    unfold ev dx
    simp only [sumR]
    rw [A.D_add, A.D_zero, A.D_mul, A.D_intCast, Lean.Grind.Semiring.pow_zero, A.D_one]
    simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_natCast]
    grind
  | succ N ih =>
    have e1 : ev t (N + 1 + 1) x = ev t (N + 1) x + ((x (N + 1) : Int) : A.R) * t ^ (N + 1) := rfl
    have e2 : ev t (N + 1 + 1) (dx x) = ev t (N + 1) (dx x) + ((dx x (N + 1) : Int) : A.R) * t ^ (N + 1) := rfl
    rw [e1, e2, A.D_add, ih, A.D_mul, A.D_intCast, A.D_pow_succ]
    unfold dx
    simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_natCast,
      Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.pow_succ]
    grind

end ev

/-! ## Step 2: `𝒟^[n] (x₀(t) F_b) = xₙ(t) Gⁿ F_b` -/

section step2

variable {A : DiffRing}

theorem eq_add_of_sub_eq {a b c : A.R} (h : a - b = c) : a = b + c := by grind

theorem ev_succ (t : A.R) (N : Nat) (x : Nat → Int) : ev t (N + 1) x = ev t N x + ((x N : Int) : A.R) * t ^ N := rfl

theorem ev_zero_fun (t : A.R) (N : Nat) : ev t N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [ev_succ, ih, Lean.Grind.Ring.intCast_zero]; grind

/-- `t x'(t)` as the polynomial with coefficients `j xⱼ` -/
theorem ev_tdx (t : A.R) (M : Nat) (x : Nat → Int) :
    ev t (M + 1) (fun j => (j : Int) * x j) = t * ev t M (dx x) := by
  have h := ev_shift t 1 (dx x) M
  rw [Lean.Grind.Semiring.pow_one] at h
  rw [← h]
  unfold ev
  apply sumR_congr
  intro j _
  dsimp only
  by_cases hj : 1 ≤ j
  · rw [ite_eq_left hj]; unfold dx; rw [show j - 1 + 1 = j by omega]
    have : ((j - 1 : Nat) : Int) + 1 = (j : Int) := by omega
    rw [this]
  · rw [ite_eq_right hj, show j = 0 by omega]; simp

theorem ev_sub (t : A.R) (N : Nat) (x y : Nat → Int) : ev t N (fun j => x j - y j) = ev t N x - ev t N y := by
  have h := ev_add t N x (fun j => -1 * y j)
  rw [ev_cmul] at h
  have e : (fun j => x j - y j) = (fun j => x j + -1 * y j) := funext fun j => by omega
  rw [e, h, Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_one]
  grind

/-- the derivative of a polynomial of degree at most `M`, by the chain rule -/
theorem D_poly (t : A.R) (M : Nat) (x : Nat → Int) (hx : x (M + 1) = 0) :
    A.D (ev t (M + 1) x) = ev t M (dx x) * A.D t := by
  rw [D_ev, hx, ev_succ]
  unfold dx
  rw [hx]
  simp only [Int.mul_zero, Lean.Grind.Ring.intCast_zero]
  grind

/-- the polynomial of the recursion, evaluated -/
theorem ev_step (t : A.R) (n M : Nat) (x y : Nat → Int) (hx : ∀ j, M + 1 ≤ j → x j = 0)
    (hy : ∀ j, M + 1 ≤ j → y j = 0) :
    ev t (M + 3) (step n x y) = (1 - 8 * t ^ 3) * ev t M (dx x) + ((16 * (n : Int) + 9 : Int) : A.R) * t ^ 2 *
      ev t (M + 1) x - ((4 * (n : Int) * (2 * n + 1) : Int) : A.R) * t * ev t (M + 1) y := by
  let z : Nat → Int := fun i => (16 * (n : Int) + 9) * x i - 8 * ((i : Int) * x i)
  let w : Nat → Int := fun i => 4 * (n : Int) * (2 * n + 1) * y i
  have hsplit : step n x y = fun j => (dx x j + (if 2 ≤ j then z (j - 2) else 0)) - (if 1 ≤ j then w (j - 1) else 0) := by
    funext j
    unfold step dx
    by_cases h2 : 2 ≤ j
    · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left (show 1 ≤ j by omega)]
      have : ((j - 2 : Nat) : Int) = (j : Int) - 2 := by omega
      simp only [z, this]
      grind
    · rw [ite_eq_right h2, ite_eq_right h2]
  have hdx : ∀ j, M ≤ j → dx x j = 0 := fun j hj => by unfold dx; rw [hx (j + 1) (by omega)]; simp
  have e1 : ev t (M + 3) (dx x) = ev t M (dx x) := ev_ext t hdx (M + 3) (by omega)
  have e2 : ev t (M + 3) (fun j => if 2 ≤ j then z (j - 2) else 0) = t ^ 2 * ev t (M + 1) z := by
    rw [show M + 3 = (M + 1) + 2 by omega, ev_shift]
  have e3 : ev t (M + 3) (fun j => if 1 ≤ j then w (j - 1) else 0) = t * ev t (M + 1) w := by
    rw [show M + 3 = (M + 2) + 1 by omega, ev_shift, Lean.Grind.Semiring.pow_one]
    congr 1
    exact ev_ext t (fun j hj => by simp only [w]; rw [hy j hj]; simp) (M + 2) (by omega)
  have ez : ev t (M + 1) z = ((16 * (n : Int) + 9 : Int) : A.R) * ev t (M + 1) x - 8 * (t * ev t M (dx x)) := by
    have h := ev_sub t (M + 1) (fun i => (16 * (n : Int) + 9) * x i) (fun i => 8 * ((i : Int) * x i))
    simp only [z]
    rw [h, ev_cmul, ev_cmul, ev_tdx]
    rw [show ((8 : Int) : A.R) = 8 from Lean.Grind.Ring.intCast_ofNat 8]
  have ew : ev t (M + 1) w = ((4 * (n : Int) * (2 * n + 1) : Int) : A.R) * ev t (M + 1) y := ev_cmul _ _ _ _
  rw [hsplit, ev_sub, ev_add, e1, e2, e3, ez, ew]
  grind

/-- `Dⁿ` of `Gᵐ`, from `DG = 4PG + 16t²G²` -/
theorem D_powG (t G P : A.R) (hDG : A.D G - 4 * P * G = 16 * t ^ 2 * G ^ 2) (m : Nat) :
    A.D (G ^ m) = (m : A.R) * G ^ m * (4 * P + 16 * t ^ 2 * G) := by
  induction m with
  | zero => rw [Lean.Grind.Semiring.pow_zero, A.D_one, Lean.Grind.Semiring.natCast_zero]; grind
  | succ m ih =>
    rw [Lean.Grind.Semiring.pow_succ, A.D_mul, ih, Lean.Grind.Semiring.natCast_succ, eq_add_of_sub_eq hDG]
    grind

/-- **Step 2**, one application of `𝒟` on weight `3/2 + 2m` -/
theorem step2_one (t G Fb P X X' : A.R) (hDG : A.D G - 4 * P * G = 16 * t ^ 2 * G ^ 2)
    (hDFb : A.D Fb - 3 * P * Fb = 9 * t ^ 2 * G * Fb) (hDt : A.D t = (1 - 8 * t ^ 3) * G) (hX : A.D X = X' * A.D t)
    (m : Nat) :
    A.D (X * G ^ m * Fb) - ((3 + 4 * (m : Int) : Int) : A.R) * P * (X * G ^ m * Fb) =
      ((1 - 8 * t ^ 3) * X' + ((16 * (m : Int) + 9 : Int) : A.R) * t ^ 2 * X) * G ^ (m + 1) * Fb := by
  rw [A.D_mul, A.D_mul, hX, hDt, D_powG t G P hDG m, eq_add_of_sub_eq hDFb]
  simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.Semiring.pow_succ]
  grind

end step2

namespace DiffRing

variable (A : DiffRing)

/-- `Q = (Ψ² − 12DΨ)/288 = 2P² − DP`, with `P = Ψ/24` -/
def Qf (P : A.R) : A.R := 2 * P ^ 2 - A.D P

/-- `𝒟^[n] f` on weight `κ/2`, with `P = Ψ/24`: `𝒟 = D − κP` and
`𝒟^[n+1] = 𝒟 𝒟^[n] − n(κ/2 + n − 1) (Ψ² − 12DΨ)/144 𝒟^[n−1]` -/
def dd (κ : Int) (P f : A.R) : Nat → A.R
  | 0 => f
  | 1 => A.D f - (κ : A.R) * P * f
  | n + 2 => A.D (dd κ P f (n + 1)) - ((κ + 4 * ((n + 1 : Nat) : Int) : Int) : A.R) * P * dd κ P f (n + 1) -
      ((((n + 1 : Nat) : Int) * (κ + 2 * (n : Int)) : Int) : A.R) * A.Qf P * dd κ P f n

end DiffRing

section step2

variable {A : DiffRing}

/-- **Step 2**: `𝒟^[n] (x₀(t) F_b) = xₙ(t) Gⁿ F_b` on weight `3/2`, for `x₀` of degree at most 1 -/
theorem step2 (t G Fb P : A.R) (hDt : A.D t = (1 - 8 * t ^ 3) * G) (hDG : A.D G - 4 * P * G = 16 * t ^ 2 * G ^ 2)
    (hDFb : A.D Fb - 3 * P * Fb = 9 * t ^ 2 * G * Fb) (hQ : A.Qf P = 4 * t * G ^ 2) {x0 : Nat → Int}
    (h0 : ∀ j, 2 ≤ j → x0 j = 0) (n : Nat) :
    A.dd 3 P (ev t 2 x0 * Fb) n = ev t (2 * n + 2) (seq x0 n) * G ^ n * Fb := by
  have hd := seq_deg h0
  suffices h : A.dd 3 P (ev t 2 x0 * Fb) n = ev t (2 * n + 2) (seq x0 n) * G ^ n * Fb ∧
      A.dd 3 P (ev t 2 x0 * Fb) (n + 1) = ev t (2 * (n + 1) + 2) (seq x0 (n + 1)) * G ^ (n + 1) * Fb from h.1
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [DiffRing.dd, seq_zero, Lean.Grind.Semiring.pow_zero]; grind
    · have e := step2_one t G Fb P (ev t 2 x0) (ev t 1 (dx x0)) hDG hDFb hDt (D_poly t 1 x0 (h0 2 (by omega))) 0
      have es := ev_step t 0 1 x0 (fun _ => 0) (fun j hj => h0 j hj) (fun _ _ => rfl)
      simp only [Lean.Grind.Semiring.pow_zero] at e
      show A.D (ev t 2 x0 * Fb) - ((3 : Int) : A.R) * P * (ev t 2 x0 * Fb) =
        ev t (1 + 3) (step 0 x0 fun _ => 0) * G ^ 1 * Fb
      rw [es, ev_zero_fun, show ev t 2 x0 * Fb = ev t 2 x0 * 1 * Fb by grind]
      simp only [Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Nat.zero_add] at e ⊢
      rw [eq_add_of_sub_eq e, Lean.Grind.Ring.intCast_zero]
      grind
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hx : ∀ j, 2 * n + 3 + 1 ≤ j → seq x0 (n + 1) j = 0 := fun j hj => hd n |>.2 j (by omega)
    have hy : ∀ j, 2 * n + 3 + 1 ≤ j → seq x0 n j = 0 := fun j hj => hd n |>.1 j (by omega)
    have e := step2_one t G Fb P (ev t (2 * n + 3 + 1) (seq x0 (n + 1))) (ev t (2 * n + 3) (dx (seq x0 (n + 1))))
      hDG hDFb hDt (D_poly t _ _ (hx _ (by omega))) (n + 1)
    have es := ev_step t (n + 1) (2 * n + 3) _ _ hx hy
    have ey : ev t (2 * n + 3 + 1) (seq x0 n) = ev t (2 * n + 2) (seq x0 n) :=
      ev_ext t (hd n).1 _ (by omega)
    show A.D (A.dd 3 P (ev t 2 x0 * Fb) (n + 1)) -
        ((3 + 4 * ((n + 1 : Nat) : Int) : Int) : A.R) * P * A.dd 3 P (ev t 2 x0 * Fb) (n + 1) -
        ((((n + 1 : Nat) : Int) * (3 + 2 * (n : Int)) : Int) : A.R) * A.Qf P * A.dd 3 P (ev t 2 x0 * Fb) n = _
    rw [ih.1, ih.2, hQ, show 2 * (n + 1) + 2 = 2 * n + 3 + 1 by omega, e,
      show 2 * (n + 1 + 1) + 2 = 2 * n + 3 + 3 by omega, seq_succ_succ, es, ey]
    simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_natCast,
      Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.pow_succ]
    grind

end step2

/-! ## Step 3: Zagier's formula -/

/-- `a(n, r) = C(n, r) (k + r)_{n−r} 2^{n−r}` with `κ = 2k`, from `a(n + 1, r + 1) = a(n, r) + (κ + 2n + 2r + 2) a(n, r + 1)` -/
def za (κ : Int) : Nat → Nat → Int
  | 0, r => if r = 0 then 1 else 0
  | n + 1, 0 => (κ + 2 * (n : Int)) * za κ n 0
  | n + 1, r + 1 => za κ n r + (κ + 2 * (n : Int) + 2 * ((r + 1 : Nat) : Int)) * za κ n (r + 1)

theorem za_above (κ : Int) (n : Nat) : ∀ r, n < r → za κ n r = 0 := by
  induction n with
  | zero => intro r hr; simp only [za]; rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro r hr
    cases r with
    | zero => omega
    | succ r => simp only [za]; rw [ih r (by omega), ih (r + 1) (by omega)]; omega

theorem za_top (κ : Int) (n : Nat) : za κ n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [za]; rw [ih, za_above κ n (n + 1) (by omega)]; omega

/-- `(n − r) a(n, r) = (r + 1)(κ + 2r) a(n, r + 1)`, which cancels the terms in `Ψ² − 12DΨ` -/
theorem za_rel (κ : Int) (n : Nat) : ∀ r, r ≤ n →
    ((n : Int) - r) * za κ n r = ((r : Int) + 1) * (κ + 2 * r) * za κ n (r + 1) := by
  induction n with
  | zero => intro r hr; rw [show r = 0 by omega, za_above κ 0 1 (by omega)]; simp
  | succ n ih =>
    intro r hr
    cases r with
    | zero =>
      simp only [za]
      by_cases hn : n = 0
      · subst hn; simp only [za]; simp
      · have h0 := ih 0 (by omega)
        simp only [Int.natCast_zero, Int.sub_zero, Int.zero_add, Int.mul_zero, Int.add_zero, Int.one_mul] at h0 ⊢
        have e : ((1 : Nat) : Int) = 1 := rfl
        rw [e]
        grind
    | succ r =>
      by_cases hrn : r + 1 ≤ n
      · have h1 := ih r (by omega)
        have h2 := ih (r + 1) hrn
        simp only [za]
        push_cast at h1 h2 ⊢
        grind
      · have hr' : r = n := by omega
        subst hr'
        simp only [za]
        rw [za_top, za_above κ r (r + 1) (by omega), za_above κ r (r + 2) (by omega)]
        simp

namespace DiffRing

variable (A : DiffRing)

/-- `∂ⁿ f` on weight `κ/2`: `∂ = D − κY` with `Y = 1/(8πy)`, as `k/(4πy) = κY` -/
def par (κ : Int) (Y f : A.R) : Nat → A.R
  | 0 => f
  | n + 1 => A.D (par κ Y f n) - ((κ + 4 * (n : Int) : Int) : A.R) * Y * par κ Y f n

theorem D_pow (x : A.R) (m : Nat) : A.D (x ^ m) = (m : A.R) * x ^ (m - 1) * A.D x := by
  cases m with
  | zero => rw [Lean.Grind.Semiring.pow_zero, A.D_one, Lean.Grind.Semiring.natCast_zero]; grind
  | succ m => rw [A.D_pow_succ]; rfl

/-- the recursion of `𝒟^[r]` at every `r`, with `𝒟^[−1]` weighted by `0` -/
theorem dd_succ (κ : Int) (P f : A.R) (r : Nat) :
    A.D (A.dd κ P f r) = A.dd κ P f (r + 1) + ((κ + 4 * (r : Int) : Int) : A.R) * P * A.dd κ P f r +
      (((r : Int) * (κ + 2 * (r : Int) - 2) : Int) : A.R) * A.Qf P * A.dd κ P f (r - 1) := by
  cases r with
  | zero =>
    simp only [dd, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.zero_mul, Lean.Grind.Ring.intCast_zero]
    grind
  | succ r =>
    have e : (((r + 1 : Nat) : Int) * (κ + 2 * ((r + 1 : Nat) : Int) - 2)) = ((r + 1 : Nat) : Int) * (κ + 2 * (r : Int)) := by
      push_cast; grind
    rw [e, show r + 1 - 1 = r by omega]
    simp only [dd]
    grind

/-- one application of `∂` to `(P − Y)ᵐ 𝒟^[r] f`, on weight `κ/2 + 2(r + m)` -/
theorem par_term (κ : Int) (P Y f : A.R) (hY : A.D Y = 2 * Y ^ 2) (n r : Nat) (hr : r ≤ n) :
    A.D ((P - Y) ^ (n - r) * A.dd κ P f r) - ((κ + 4 * (n : Int) : Int) : A.R) * Y * ((P - Y) ^ (n - r) * A.dd κ P f r) =
      -((((n - r : Nat) : Int) : A.R) * A.Qf P * (P - Y) ^ (n - r - 1) * A.dd κ P f r) +
      ((κ + 2 * (n : Int) + 2 * (r : Int) : Int) : A.R) * (P - Y) ^ (n - r + 1) * A.dd κ P f r +
      (P - Y) ^ (n - r) * A.dd κ P f (r + 1) +
      (((r : Int) * (κ + 2 * (r : Int) - 2) : Int) : A.R) * A.Qf P * (P - Y) ^ (n - r) * A.dd κ P f (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show r + m - r = m by omega, A.D_mul, D_pow, A.dd_succ, A.D_sub, hY]
  have hP : A.D P = 2 * P ^ 2 - A.Qf P := by unfold Qf; grind
  rw [hP]
  simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.Ring.intCast_sub, Lean.Grind.Semiring.natCast_add]
  cases m with
  | zero =>
    simp only [Nat.zero_sub, Nat.zero_add, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_one,
      Lean.Grind.Semiring.natCast_zero]
    grind
  | succ m =>
    simp only [show m + 1 - 1 = m by omega, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.natCast_succ]
    grind

end DiffRing

section zagier

variable {A : DiffRing}

theorem sumR_shift (f : Nat → A.R) (N : Nat) : sumR f (N + 1) = f 0 + sumR (fun r => f (r + 1)) N := by
  induction N with
  | zero => simp only [sumR]; grind
  | succ N ih => rw [sumR, ih]; simp only [sumR]; grind

theorem D_sumR (f : Nat → A.R) (N : Nat) : A.D (sumR f N) = sumR (fun r => A.D (f r)) N := by
  induction N with
  | zero => exact A.D_zero
  | succ N ih => simp only [sumR]; rw [A.D_add, ih]

theorem sumR_neg (f : Nat → A.R) (N : Nat) : sumR (fun r => -f r) N = -sumR f N := by
  induction N with
  | zero => simp only [sumR]; grind
  | succ N ih => simp only [sumR, ih]; grind

theorem sumR_zero (N : Nat) : sumR (A := A) (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumR, ih]; grind

theorem sumR_sub_mul (c : A.R) (u v : Nat → A.R) (N : Nat) :
    sumR u N - c * sumR v N = sumR (fun r => u r - c * v r) N := by
  induction N with
  | zero => simp only [sumR]; grind
  | succ N ih => simp only [sumR]; rw [← ih]; grind

theorem sumR_four (a u v w x : Nat → A.R) (N : Nat) :
    sumR (fun r => a r * (-u r + v r + w r + x r)) N = -sumR (fun r => a r * u r) N + sumR (fun r => a r * v r) N +
      sumR (fun r => a r * w r) N + sumR (fun r => a r * x r) N := by
  induction N with
  | zero => simp only [sumR]; grind
  | succ N ih => simp only [sumR]; rw [ih]; grind

/-- **Step 3**, Zagier's formula: `∂ⁿ f = Σ_r a(n, r) (Ψ*/24)^{n−r} 𝒟^[r] f`, with `Ψ*/24 = P − Y` -/
theorem zagier (κ : Int) (P Y f : A.R) (hY : A.D Y = 2 * Y ^ 2) (n : Nat) :
    A.par κ Y f n = sumR (fun r => ((za κ n r : Int) : A.R) * (P - Y) ^ (n - r) * A.dd κ P f r) (n + 1) := by
  induction n with
  | zero =>
    simp only [DiffRing.par, sumR, za, DiffRing.dd, Nat.sub_self, Lean.Grind.Semiring.pow_zero, ↓reduceIte,
      Lean.Grind.Ring.intCast_one]
    grind
  | succ n ih =>
    -- `∂` of the sum, term by term
    have h1 : A.par κ Y f (n + 1) = sumR (fun r => ((za κ n r : Int) : A.R) *
        (-((((n - r : Nat) : Int) : A.R) * A.Qf P * (P - Y) ^ (n - r - 1) * A.dd κ P f r) +
        ((κ + 2 * (n : Int) + 2 * (r : Int) : Int) : A.R) * (P - Y) ^ (n - r + 1) * A.dd κ P f r +
        (P - Y) ^ (n - r) * A.dd κ P f (r + 1) +
        (((r : Int) * (κ + 2 * (r : Int) - 2) : Int) : A.R) * A.Qf P * (P - Y) ^ (n - r) * A.dd κ P f (r - 1)))
        (n + 1) := by
      simp only [DiffRing.par]
      rw [ih, D_sumR, sumR_sub_mul]
      apply sumR_congr
      intro r hr
      have ht := eq_add_of_sub_eq (A.par_term κ P Y f hY n r (by omega))
      rw [show ((za κ n r : Int) : A.R) * (P - Y) ^ (n - r) * A.dd κ P f r =
        ((za κ n r : Int) : A.R) * ((P - Y) ^ (n - r) * A.dd κ P f r) by grind, A.D_cmul, ht]
      grind
    rw [h1, sumR_four]
    -- the terms in `Q = (Ψ² − 12DΨ)/288` cancel
    have hq : sumR (fun r => ((za κ n r : Int) : A.R) * ((((n - r : Nat) : Int) : A.R) * A.Qf P *
          (P - Y) ^ (n - r - 1) * A.dd κ P f r)) (n + 1) =
        sumR (fun r => ((za κ n r : Int) : A.R) * ((((r : Int) * (κ + 2 * (r : Int) - 2) : Int) : A.R) * A.Qf P *
          (P - Y) ^ (n - r) * A.dd κ P f (r - 1))) (n + 1) := by
      conv => lhs; rw [sumR]
      conv => rhs; rw [sumR_shift]
      simp only [Nat.sub_self, Int.natCast_zero, Int.zero_mul, Lean.Grind.Ring.intCast_zero]
      rw [sumR_congr (g := fun r => ((za κ n (r + 1) : Int) : A.R) * (((((r + 1 : Nat) : Int) *
          (κ + 2 * ((r + 1 : Nat) : Int) - 2) : Int) : A.R) * A.Qf P * (P - Y) ^ (n - (r + 1)) *
          A.dd κ P f (r + 1 - 1))) fun r hr => ?_]
      · grind
      · have hz := za_rel κ n r (by omega)
        rw [show n - (r + 1) = n - r - 1 by omega, show r + 1 - 1 = r by omega]
        have e : ((za κ n r : Int) : A.R) * (((n - r : Nat) : Int) : A.R) = ((za κ n (r + 1) : Int) : A.R) *
            ((((r + 1 : Nat) : Int) * (κ + 2 * ((r + 1 : Nat) : Int) - 2) : Int) : A.R) := by
          rw [← Lean.Grind.Ring.intCast_mul, ← Lean.Grind.Ring.intCast_mul]
          congr 1
          rw [show ((n - r : Nat) : Int) = (n : Int) - r by omega]
          push_cast
          grind
        grind
    -- the rest is the recursion of `a(n, r)`
    have hW : ∀ N, sumR (fun r => ((((κ + 2 * (n : Int) + 2 * (r : Int)) * za κ n r : Int) : A.R) *
        (P - Y) ^ (n + 1 - r) * A.dd κ P f r)) N = sumR (fun r => ((za κ n r : Int) : A.R) *
        (((κ + 2 * (n : Int) + 2 * (r : Int) : Int) : A.R) * (P - Y) ^ (n - r + 1) * A.dd κ P f r)) N ∨ n + 1 < N := by
      intro N
      by_cases hN : N ≤ n + 1
      · left
        apply sumR_congr
        intro r hr
        rw [show n + 1 - r = n - r + 1 by omega, Lean.Grind.Ring.intCast_mul]
        grind
      · right; omega
    have hB := (hW (n + 1)).resolve_right (by omega)
    have hlast : sumR (fun r => ((((κ + 2 * (n : Int) + 2 * (r : Int)) * za κ n r : Int) : A.R) *
        (P - Y) ^ (n + 1 - r) * A.dd κ P f r)) (n + 2) = sumR (fun r => ((((κ + 2 * (n : Int) + 2 * (r : Int)) *
        za κ n r : Int) : A.R) * (P - Y) ^ (n + 1 - r) * A.dd κ P f r)) (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 by omega, sumR, za_above κ n (n + 1) (by omega), Int.mul_zero,
        Lean.Grind.Ring.intCast_zero]
      grind
    rw [sumR_shift] at hlast
    conv => rhs; rw [sumR_shift]
    rw [← hB, ← hlast]
    simp only [za, Nat.sub_zero, Int.natCast_zero, Int.mul_zero, Int.add_zero]
    have hsplit : sumR (fun r => ((za κ (n + 1) (r + 1) : Int) : A.R) * (P - Y) ^ (n + 1 - (r + 1)) *
        A.dd κ P f (r + 1)) (n + 1) = sumR (fun r => ((za κ n r : Int) : A.R) * ((P - Y) ^ (n - r) *
        A.dd κ P f (r + 1))) (n + 1) + sumR (fun r => ((((κ + 2 * (n : Int) + 2 * ((r + 1 : Nat) : Int)) *
        za κ n (r + 1) : Int) : A.R) * (P - Y) ^ (n + 1 - (r + 1)) * A.dd κ P f (r + 1))) (n + 1) := by
      rw [← sumR_add]
      apply sumR_congr
      intro r _
      simp only [za]
      rw [show n + 1 - (r + 1) = n - r by omega, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul]
      grind
    simp only [za] at hsplit
    rw [hsplit, hq]
    grind

end zagier

/-! ## Steps 4 to 6 -/

/-- `step` is linear -/
theorem step_lin (n : Nat) (c : Int) (x y x' y' : Nat → Int) :
    step n (fun j => x j + c * y j) (fun j => x' j + c * y' j) = fun j => step n x x' j + c * step n y y' j := by
  funext j
  unfold step
  by_cases h2 : 2 ≤ j
  · simp only [h2, show 1 ≤ j by omega, ↓reduceIte]; grind
  · by_cases h1 : 1 ≤ j
    · simp only [h2, h1, ↓reduceIte]; grind
    · simp only [h2, h1, ↓reduceIte]; grind

theorem seq_lin (c : Int) (x y : Nat → Int) (n : Nat) :
    seq (fun j => x j + c * y j) n = fun j => seq x n j + c * seq y n j := by
  suffices h : seq (fun j => x j + c * y j) n = (fun j => seq x n j + c * seq y n j) ∧
      seq (fun j => x j + c * y j) (n + 1) = (fun j => seq x (n + 1) j + c * seq y (n + 1) j) from h.1
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [seq_one, seq_one, seq_one]
    have h := step_lin 0 c x y (fun _ => 0) (fun _ => 0)
    rw [show (fun j : Nat => (fun _ : Nat => (0 : Int)) j + c * (fun _ : Nat => (0 : Int)) j) = (fun _ => 0) from
      funext fun _ => by simp] at h
    exact h
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [seq_succ_succ, seq_succ_succ, seq_succ_succ, ih.1, ih.2, step_lin]

/-- `f = F_b − 2F_c = (1 − 2t) F_b` -/
def f0 : Nat → Int := fun j => b0 j + -2 * c0 j

theorem f0_seq (n : Nat) : seq f0 n 0 = bn n 0 - 2 * cn n 0 := by
  unfold f0 bn cn
  rw [seq_lin]
  show seq b0 n 0 + -2 * seq c0 n 0 = _
  omega

theorem mul_pow {α : Type} [Lean.Grind.CommRing α] (a b : α) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih => simp only [Lean.Grind.Semiring.pow_succ, ih]; grind

theorem one_pow {α : Type} [Lean.Grind.CommRing α] (n : Nat) : (1 : α) ^ n = 1 := by
  induction n with
  | zero => exact Lean.Grind.Semiring.pow_zero 1
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ, ih]; grind

/-- the value at a point, a ring map to a commutative ring `K` standing for `ℂ` -/
structure Value (A : DiffRing) where
  K : Type
  [ring : Lean.Grind.CommRing K]
  φ : A.R → K
  map_add : ∀ x y, φ (x + y) = φ x + φ y
  map_mul : ∀ x y, φ (x * y) = φ x * φ y
  map_intCast : ∀ c : Int, φ (c : A.R) = @Int.cast K Lean.Grind.Ring.intCast c

attribute [instance] Value.ring

instance Value.instIntCast {A : DiffRing} (V : Value A) : IntCast V.K := Lean.Grind.Ring.intCast

namespace Value

variable {A : DiffRing} (V : Value A)

theorem map_zero : V.φ 0 = 0 := by
  have := V.map_intCast 0; rw [Lean.Grind.Ring.intCast_zero, Lean.Grind.Ring.intCast_zero] at this; exact this

theorem map_one : V.φ 1 = 1 := by
  have := V.map_intCast 1; rw [Lean.Grind.Ring.intCast_one, Lean.Grind.Ring.intCast_one] at this; exact this

theorem map_pow (x : A.R) (n : Nat) : V.φ (x ^ n) = V.φ x ^ n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, V.map_one]
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, V.map_mul, ih]

/-- a polynomial at `t = 0` -/
theorem map_ev (t : A.R) (ht : V.φ t = 0) (x : Nat → Int) (N : Nat) : V.φ (ev t (N + 1) x) = (x 0 : V.K) := by
  induction N with
  | zero =>
    show V.φ (0 + ((x 0 : Int) : A.R) * t ^ 0) = _
    rw [V.map_add, V.map_mul, V.map_zero, V.map_intCast, V.map_pow]; grind
  | succ N ih =>
    rw [ev_succ, V.map_add, ih, V.map_mul, V.map_pow, ht, Lean.Grind.Semiring.pow_succ]; grind

/-- **Step 4**: where `Ψ* = 0`, `∂ⁿ f = 𝒟^[n] f` -/
theorem map_par (κ : Int) (P Y f : A.R) (hY : A.D Y = 2 * Y ^ 2) (hS : V.φ (P - Y) = 0) (n : Nat) :
    V.φ (A.par κ Y f n) = V.φ (A.dd κ P f n) := by
  rw [zagier κ P Y f hY n, sumR]
  have h : ∀ N, N ≤ n → V.φ (sumR (fun r => ((za κ n r : Int) : A.R) * (P - Y) ^ (n - r) * A.dd κ P f r) N) = 0 := by
    intro N hN
    induction N with
    | zero => exact V.map_zero
    | succ N ih =>
      simp only [sumR]
      rw [V.map_add, ih (by omega), V.map_mul, V.map_mul, V.map_pow, hS,
        show n - N = (n - N - 1) + 1 by omega, Lean.Grind.Semiring.pow_succ]
      grind
  rw [V.map_add, h n (Nat.le_refl n), za_top, Nat.sub_self, Lean.Grind.Semiring.pow_zero, Lean.Grind.Ring.intCast_one]
  grind

end Value

/-- The hypotheses of `proofs/cubic.md`, "## Law (47)": the identities of Step 1, the values of Step 4, the
Fricke step 5, and `∂η³/η³ = E₂*/8` of Step 6. `κ = 2k` doubles the weight; `P = Ψ/24`, `Y = 1/(8πy)`, so that
`P − Y = Ψ*/24` and `∂ = D − κY` on weight `k`. -/
structure Law47 (A : DiffRing) extends Value A where
  /-- `t = a/(2c)` -/
  t : A.R
  /-- `G = c²/6`, of weight 2 -/
  G : A.R
  /-- `F_b = η(3τ)³`, of weight `3/2` -/
  Fb : A.R
  /-- `P = Ψ/24 = (E₂ − a²)/24` -/
  P : A.R
  /-- `Y = 1/(8πy)` -/
  Y : A.R
  /-- Step 1: `Dt = (1 − 8t³) G`, from `12 Da = aΨ + 4c³` and `12 Dc = c(E₂ + 3a²)` -/
  Dt : A.D t = (1 - 8 * t ^ 3) * G
  /-- Step 1: `𝒟G = 16t²G²` -/
  DG : A.D G - 4 * P * G = 16 * t ^ 2 * G ^ 2
  /-- Step 1: `𝒟F_b = 9t²G F_b`, from `8 DF_b = F_b (E₂ + 2a²)` -/
  DFb : A.D Fb - 3 * P * Fb = 9 * t ^ 2 * G * Fb
  /-- Step 1: `(Ψ² − 12DΨ)/144 = 8tG²`, from Ramanujan's `12 DE₂ = E₂² − E₄` and `E₄ = a(a³ + 8c³)` -/
  Q : A.Qf P = 4 * t * G ^ 2
  /-- `D(1/y) = 1/(4πy²)` -/
  DY : A.D Y = 2 * Y ^ 2
  /-- Step 4: `a(ρ₃) = 0`, as `γ = (-1 -1; 3 2)` fixes `ρ₃` with `a(γτ) = (2/3)(3τ + 2) a(τ)` -/
  t0 : φ t = 0
  /-- Step 4: `E₂*(ρ₃) = 0`, as `ρ₃` is equivalent to `ω` -/
  S0 : φ (P - Y) = 0
  /-- `∂ⁿη³/η³(τ₁)` -/
  L : Nat → K
  /-- `27(ρ₃ + 1)²` -/
  μ : K
  /-- Step 5: `f(−1/3τ) = −9(−iτ)^{3/2} η(9τ)³`, and `∂` commutes with the slash action (RVZ §4) -/
  fricke : ∀ n, L n * μ ^ n * φ Fb = φ (A.par 3 Y ((1 - 2 * t) * Fb) n)
  /-- `E₂*(τ₁)` -/
  e : K
  /-- Step 6: `∂η³/η³ = E₂*/8` -/
  norm : 8 * L 1 = e
  μinv : K
  μ_inv : μ * μinv = 1
  Fbinv : K
  Fb_inv : φ Fb * Fbinv = 1

namespace Law47

variable {A : DiffRing} (H : Law47 A)

/-- Steps 2 to 4: `∂ⁿ f/f(ρ₃) = (bₙ(0) − 2cₙ(0)) G(ρ₃)ⁿ` -/
theorem at_rho (n : Nat) :
    H.φ (A.par 3 H.Y ((1 - 2 * H.t) * H.Fb) n) = ((bn n 0 - 2 * cn n 0 : Int) : H.K) * H.φ H.G ^ n * H.φ H.Fb := by
  have hf : ev H.t 2 f0 = 1 - 2 * H.t := by
    show 0 + ((f0 0 : Int) : A.R) * H.t ^ 0 + ((f0 1 : Int) : A.R) * H.t ^ 1 = _
    rw [show f0 0 = 1 by decide, show f0 1 = -2 by decide, Lean.Grind.Ring.intCast_one, Lean.Grind.Ring.intCast_neg,
      Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_one, show ((2 : Int) : A.R) = 2 from Lean.Grind.Ring.intCast_ofNat 2]
    grind
  have h0 : ∀ j, 2 ≤ j → f0 j = 0 := fun j hj => by
    unfold f0 b0 c0; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  rw [H.toValue.map_par 3 H.P H.Y _ H.DY H.S0 n, ← hf, step2 H.t H.G H.Fb H.P H.Dt H.DG H.DFb H.Q h0 n,
    H.map_mul, H.map_mul, H.toValue.map_ev H.t H.t0, H.toValue.map_pow, f0_seq]

/-- **(47)**: `(−16)ⁿ ∂ⁿη³/η³(τ₁) = E₂*(τ₁)ⁿ (bₙ(0) − 2cₙ(0))` -/
theorem law47_values (n : Nat) : (-16) ^ n * H.L n = H.e ^ n * ((bn n 0 - 2 * cn n 0 : Int) : H.K) := by
  have hc : ∀ m, H.L m * H.μ ^ m = ((bn m 0 - 2 * cn m 0 : Int) : H.K) * H.φ H.G ^ m := by
    intro m
    have h := H.fricke m
    rw [H.at_rho m] at h
    have := congrArg (· * H.Fbinv) h
    have hi := H.Fb_inv
    grind
  have h1 := hc 1
  rw [show bn 1 0 - 2 * cn 1 0 = -2 by decide] at h1
  -- `e μ = −16 G(ρ₃)`
  have he : H.e * H.μ = -16 * H.φ H.G := by
    rw [← H.norm]
    rw [Lean.Grind.Semiring.pow_one, Lean.Grind.Semiring.pow_one, Lean.Grind.Ring.intCast_neg,
      show ((2 : Int) : H.K) = 2 from Lean.Grind.Ring.intCast_ofNat 2] at h1
    grind
  have hn := hc n
  have key : (-16) ^ n * H.L n * H.μ ^ n = H.e ^ n * ((bn n 0 - 2 * cn n 0 : Int) : H.K) * H.μ ^ n := by
    have : ((-16) * H.φ H.G) ^ n = (H.e * H.μ) ^ n := by rw [he]
    rw [mul_pow, mul_pow] at this
    grind
  have hμ : H.μ ^ n * H.μinv ^ n = 1 := by rw [← mul_pow, H.μ_inv, one_pow]
  have := congrArg (· * H.μinv ^ n) key
  grind

/-- **(47)**: `(−16/E₂*(τ₁))ⁿ ∂ⁿη³/η³(τ₁)` is `−2cₙ(0)` at `n ≡ 1`, `0` at `n ≡ 2`, and RVZ's second branch
`bₙ(0)` at `n ≡ 0 (mod 3)` -/
theorem law47 (n : Nat) :
    (n % 3 = 1 → (-16) ^ n * H.L n = H.e ^ n * ((-2 * cn n 0 : Int) : H.K)) ∧
      (n % 3 = 2 → (-16) ^ n * H.L n = 0) ∧ (n % 3 = 0 → (-16) ^ n * H.L n = H.e ^ n * ((bn n 0 : Int) : H.K)) := by
  have b := branch_values n
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [H.law47_values, b.1 h]
  · rw [H.law47_values, b.2.1 h, Lean.Grind.Ring.intCast_zero]; grind
  · rw [H.law47_values, b.2.2 h]

end Law47

/-! ## The hypotheses hold together -/

/-- `ℤ` with the zero derivation -/
abbrev zeroRing : DiffRing where
  R := Int
  D := fun _ => 0
  D_add := fun _ _ => by omega
  D_mul := fun _ _ => by simp

theorem zeroRing_par (f : Int) (n : Nat) : zeroRing.par 3 0 f (n + 1) = 0 := by
  show (0 : Int) - _ * (0 : Int) * _ = 0
  simp

/-- the hypotheses of (47) in `ℤ` with the zero derivation, `t = G = P = Y = 0`, `F_b = 1` and `E₂*(τ₁) = 0` -/
def law47Model : Law47 zeroRing where
  K := Int
  φ := fun x => x
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_intCast := fun _ => rfl
  t := (0 : Int)
  G := (0 : Int)
  Fb := (1 : Int)
  P := (0 : Int)
  Y := (0 : Int)
  Dt := by decide
  DG := by decide
  DFb := by decide
  Q := by decide
  DY := by decide
  t0 := rfl
  S0 := by decide
  L := fun n => if n = 0 then 1 else 0
  μ := 1
  fricke := fun n => by
    cases n with
    | zero => decide
    | succ n =>
      show (if n + 1 = 0 then (1 : Int) else 0) * 1 ^ (n + 1) * 1 = zeroRing.par 3 0 _ (n + 1)
      rw [zeroRing_par]; simp
  e := 0
  norm := by decide
  μinv := 1
  μ_inv := by decide
  Fbinv := 1
  Fb_inv := by decide

theorem law47_consistent : ∃ A : DiffRing, Nonempty (Law47 A) := ⟨zeroRing, ⟨law47Model⟩⟩

end ThetaLaws.Eta27
