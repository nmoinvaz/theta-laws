import ThetaLaws.Congruences.Higher
import ThetaLaws.Congruences.Quartic

/-!
# (127): Lemmas J and P and the first claim of Proposition Q

`proofs/root-numbers-higher.md`, quartic twists. `K = ℚ(i)`, `D = u P` with `u = i^m (1 + i)^n` and
`P = Π πⱼ^{eⱼ}`, the `πⱼ` primary.

* `lemmaJ_jacobi`: `J(χ, χ) = -χ(-1) π`, from the pairing of the terms of `J`, `|J|² = p` and `π ∣ J`. Lean proves
  the arithmetic in `ℤ[i]`: the congruence `-χ(-1) J ≡ 1 (mod 2 + 2i)` and that a primary element of norm `p`
  divisible by `π` is `π`.
* `lemmaJ_gauss`: `g(χ)² = -χ(-1) π √p` and `g(χ̄)² = -χ(-1) π̄ √p`, from `g(χ)² = J g(ρ)` and `g(ρ) = √p`.
* `lemmaJ_sign`: `(-π̄/π)₂ = (-1)^{(p-1)/4}`, from the Legendre and Jacobi symbol laws. `PropQSign.lean` proves it with no hypothesis on a symbol, and `lemmaP_split` and `lemmaP_inert` without `euler_m1`.
* `lemmaP_split`, `lemmaP_inert`: `e_{πⱼ}(Φ_D)² = (πⱼ/|πⱼ|)^{eⱼ} (-1)^{tⱼ} εⱼ`, from Tate's formula for the local
  constant, the Gauss sums of Lemma J and the tame formula.
* `propQ`: (127) holds at `D` if and only if `e_𝔮(Φ_D)² = i^m ζ₈^n (u, P)_{𝔮,2} (-1)^{log₂ c + k}`, from Lemma P,
  `W = i e_𝔮 Π e_{πⱼ}`, `pairs_symbol` and the triviality of the pairs, whose finite part is `primary_pairs`.

The values of characters and local constants live in a commutative ring `R`, standing for `ℂ`. The hypotheses are
named after their sources: [IR] K. Ireland, M. Rosen, A Classical Introduction to Modern Number Theory, Springer
1990; [Tate] J. Tate, Number theoretic background, Proc. Sympos. Pure Math. 33 (1979), part 2, 3–26,
<https://ncatlab.org/nlab/files/TateNumberTheory.pdf>; [Neukirch] J. Neukirch, Algebraic Number Theory, Springer
1999.
-/

namespace ThetaLaws.Congruences.PropQ

open Lean.Grind ThetaLaws.Congruences.PropT ThetaLaws.Congruences.Higher

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## Gaussian integers -/

/-- `a + b i` as `(a, b)` -/
abbrev GI := Int × Int

def gmul (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def gnorm (x : GI) : Int := x.1 * x.1 + x.2 * x.2

def gconj (x : GI) : GI := (x.1, -x.2)

/-- `x ∣ y` in `ℤ[i]` -/
def gdvd (x y : GI) : Prop := ∃ w, y = gmul x w

/-- `x ≡ 1 (mod 2 + 2i)` -/
def primary (x : GI) : Prop := gdvd (2, 2) (x.1 - 1, x.2)

/-- `Σ ws` -/
def gsum (ws : List GI) : GI := ws.foldr (fun w acc => (w.1 + acc.1, w.2 + acc.2)) (0, 0)

theorem dvd22 (a b : Int) : gdvd (2, 2) (a, b) ↔ 4 ∣ a + b ∧ 4 ∣ b - a := by
  constructor
  · rintro ⟨w, h⟩
    simp only [gmul, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨⟨w.1, by omega⟩, ⟨w.2, by omega⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨(c, d), by simp only [gmul, Prod.mk.injEq]; omega⟩

theorem gnorm_mul (x y : GI) : gnorm (gmul x y) = gnorm x * gnorm y := by
  simp only [gnorm, gmul]
  grind

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem sq_le_one (a : Int) (h1 : a * a ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · by_cases h : -1 ≤ a
    · exact h
    · have : 2 * (-a) ≤ (-a) * (-a) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.neg_mul_neg] at this
      omega
  · by_cases h : a ≤ 1
    · exact h
    · have : 2 * a ≤ a * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

/-- the units of `ℤ[i]` are `±1, ±i` -/
theorem unit_cases (w : GI) (h : gnorm w = 1) : w = (1, 0) ∨ w = (-1, 0) ∨ w = (0, 1) ∨ w = (0, -1) := by
  obtain ⟨a, b⟩ := w
  simp only [gnorm] at h
  have ha0 : 0 ≤ a * a := sq_nonneg a
  have hb0 : 0 ≤ b * b := sq_nonneg b
  obtain ⟨ha1, ha2⟩ := sq_le_one a (by omega)
  obtain ⟨hb1, hb2⟩ := sq_le_one b (by omega)
  rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;>
    rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;> simp_all

/-- a primary element has norm `≡ 1 (mod 4)` -/
theorem norm_primary {x : GI} (h : primary x) : gnorm x % 4 = 1 := by
  obtain ⟨a, b⟩ := x
  unfold primary at h
  rw [dvd22] at h
  simp only at h
  obtain ⟨t, rfl⟩ : 2 ∣ b := by omega
  obtain ⟨s, rfl⟩ : ∃ s, a = 2 * s + 1 := ⟨a / 2, by omega⟩
  have : gnorm (2 * s + 1, 2 * t) = 4 * (s * s + s + t * t) + 1 := by
    simp only [gnorm]
    grind
  omega

/-- A primary element of `ℤ[i]` divisible by a primary `π` of the same nonzero norm is `π`: the quotient is a
unit, and `1` is the only unit `≡ 1 (mod 2 + 2i)`. -/
theorem primary_unique (π x : GI) (hπ : primary π) (hx : primary x) (hd : gdvd π x) (hn : gnorm x = gnorm π)
    (h0 : gnorm π ≠ 0) : x = π := by
  obtain ⟨w, rfl⟩ := hd
  have hw : gnorm w = 1 := by
    rw [gnorm_mul] at hn
    have : gnorm π * gnorm w = gnorm π * 1 := by rw [hn, Int.mul_one]
    exact Int.eq_of_mul_eq_mul_left h0 this
  obtain ⟨a, b⟩ := π
  unfold primary at hπ hx
  rw [dvd22] at hπ hx
  rcases unit_cases w hw with rfl | rfl | rfl | rfl <;> simp only [gmul] at hx ⊢
  · simp
  all_goals exfalso; omega

theorem gsum_parity (ws : List GI) (h : ∀ w ∈ ws, gnorm w = 1) :
    2 ∣ (gsum ws).1 + (gsum ws).2 + ws.length := by
  induction ws with
  | nil => exact ⟨0, rfl⟩
  | cons w ws ih =>
    have hw := unit_cases w (h w (by simp))
    have ih' := ih (fun v hv => h v (by simp [hv]))
    simp only [gsum, List.foldr_cons, List.length_cons] at ih' ⊢
    rcases hw with rfl | rfl | rfl | rfl <;> simp only at * <;> omega

/-! ## Lemma J -/

/-- **Lemma J, first claim.** Let `π` be primary of norm `p`, `c = χ(-1) = ±1`, and `J = J(χ, χ)`. By the pairing
of the terms of `J` at `a` and `1 - a` [IR, Ch. 8 §3], `J = χ(-1) + 2 Σ_w w` over `(p - 3)/2` values `w = χ(·)` of
norm 1 (`jacobi_pairs`). With `|J|² = p` [IR, Ch. 8 §3, Cor. to Prop. 8.3.3] (`irelandRosen_jacobi_norm`) and
`J ≡ 0 (mod π)`, as the degree of `a^{(p-1)/4} (1 - a)^{(p-1)/4}` is below `p - 1` (`jacobi_mod_pi`):
`-χ(-1) J = π`. -/
theorem lemmaJ_jacobi (π J : GI) (c : Int) (ws : List GI) (hc : c = 1 ∨ c = -1) (hπ : primary π)
    (h0 : gnorm π ≠ 0)
    (jacobi_pairs : J = (c + 2 * (gsum ws).1, 2 * (gsum ws).2) ∧ (∀ w ∈ ws, gnorm w = 1)
      ∧ 2 * ws.length + 3 = gnorm π)
    (irelandRosen_jacobi_norm : gnorm J = gnorm π) (jacobi_mod_pi : gdvd π J) :
    gmul (-c, 0) J = π := by
  obtain ⟨hJ, hu, hlen⟩ := jacobi_pairs
  have hpar := gsum_parity ws hu
  have hp4 := norm_primary hπ
  apply primary_unique π _ hπ _ _ _ h0
  · unfold primary
    rw [dvd22, hJ]
    simp only [gmul]
    rcases hc with rfl | rfl <;> constructor <;> omega
  · obtain ⟨w, hw⟩ := jacobi_mod_pi
    refine ⟨gmul (-c, 0) w, ?_⟩
    rw [hw]
    simp only [gmul, Prod.mk.injEq]
    constructor <;> grind
  · rw [gnorm_mul, irelandRosen_jacobi_norm]
    simp only [gnorm]
    rcases hc with rfl | rfl <;> omega

/-- `a + b I` in `R`, with `I² = -1` -/
def emb {R : Type} [CommRing R] (I : R) (x : GI) : R := ((x.1 : Int) : R) + ((x.2 : Int) : R) * I

variable {R : Type} [CommRing R]

/-- **Lemma J, second claim.** With `J = -χ(-1) π` (`lemmaJ_jacobi`), `g(χ)² = J(χ, χ) g(ρ)` and its conjugate
[IR, Ch. 8 §3, Prop. 8.3.3] (`irelandRosen_8_3_3`, `irelandRosen_8_3_3_conj`) and `g(ρ) = √p`, Gauss's sign
[IR, Ch. 6 §4] (`gauss_sign`): `g(χ)² = -χ(-1) π √p` and `g(χ̄)² = -χ(-1) π̄ √p`. -/
theorem lemmaJ_gauss (I gχ gχb gρ sp : R) (π J : GI) (c : Int) (hc : c = 1 ∨ c = -1)
    (hJ : gmul (-c, 0) J = π)
    (irelandRosen_8_3_3 : gχ * gχ = emb I J * gρ) (irelandRosen_8_3_3_conj : gχb * gχb = emb I (gconj J) * gρ)
    (gauss_sign : gρ = sp) :
    gχ * gχ = -((c : Int) : R) * emb I π * sp ∧ gχb * gχb = -((c : Int) : R) * emb I (gconj π) * sp := by
  obtain ⟨j1, j2⟩ := J
  obtain ⟨p1, p2⟩ := π
  simp only [gmul, Prod.mk.injEq] at hJ
  obtain ⟨h1, h2⟩ := hJ
  rw [irelandRosen_8_3_3, irelandRosen_8_3_3_conj, gauss_sign]
  simp only [emb, gconj]
  rcases hc with rfl | rfl
  · have e1 : p1 = -j1 := by omega
    have e2 : p2 = -j2 := by omega
    subst e1 e2
    constructor <;> grind
  · have e1 : p1 = j1 := by omega
    have e2 : p2 = j2 := by omega
    subst e1 e2
    constructor <;> grind

/-- **Lemma J, third claim.** `π = A + B i` of prime norm `p = A² + B² ≡ 1 (mod 4)`. As `-π̄ = -2A + π`, the symbol
`(-π̄/π)₂` is the Legendre symbol `(-2A/p)` (`irelandRosen_residue`). With multiplicativity, `(-1/p) = 1`, the
supplement for 2, Jacobi reciprocity `(|A|/p) = (p/|A|)` and the Jacobi symbol mod `|A|` [IR, Ch. 5]:
`(-π̄/π)₂ = (-1)^{(p-1)/4}`. `leg x = (x/p)` and `jac x = (x/|A|)`. -/
theorem lemmaJ_sign (A B p sym : Int) (leg jac : Int → Int) (hp : p = A * A + B * B) (hp4 : p % 4 = 1)
    (irelandRosen_residue : sym = leg (-2 * A))
    (legendre_mul : ∀ x y, leg (x * y) = leg x * leg y)
    (euler_m1 : leg (-1) = 1)
    (supplement_2 : leg 2 = if p % 8 = 1 then 1 else -1)
    (jacobi_reciprocity : leg (A.natAbs : Int) = jac p)
    (jacobi_mod : ∀ x y, (A.natAbs : Int) ∣ x - y → jac x = jac y)
    (jacobi_sq : jac (B * B) = 1) :
    sym = if (p - 1) / 4 % 2 = 0 then 1 else -1 := by
  have hA : leg A = leg (A.natAbs : Int) := by
    rcases Int.natAbs_eq A with h | h
    · rw [← h]
    · have e : A = -1 * (A.natAbs : Int) := by omega
      rw [e, legendre_mul, euler_m1, Int.one_mul]
      congr 1
      omega
  have hmod : jac p = jac (B * B) := by
    apply jacobi_mod
    refine ⟨(A.natAbs : Int), ?_⟩
    rw [hp]
    have : (A.natAbs : Int) * (A.natAbs : Int) = A * A := by
      rcases Int.natAbs_eq A with h | h
      · rw [← h]
      · conv => rhs; rw [h]
        rw [Int.neg_mul_neg]
    omega
  rw [irelandRosen_residue, show -2 * A = -1 * (2 * A) by omega, legendre_mul, legendre_mul, euler_m1, hA,
    jacobi_reciprocity, hmod, jacobi_sq, supplement_2]
  by_cases h8 : p % 8 = 1
  · have : (p - 1) / 4 % 2 = 0 := by omega
    simp only [h8, this, ↓reduceIte]
    omega
  · have : ¬ (p - 1) / 4 % 2 = 0 := by omega
    simp only [h8, this, ↓reduceIte]
    omega

/-! ## Lemma P -/

/-- **Lemma P at a split `πⱼ`**, of norm `p`, with exponent `e ∈ {1, 2, 3}`. `E = e_{πⱼ}(Φ_D)`, `z = πⱼ/|πⱼ|`,
`zb = π̄ⱼ/|πⱼ|`, `kap = κ(πⱼ)`, `s1 = ((-1)^e (-Dⱼ)/πⱼ)₂`, `s2 = (-π̄ⱼ/πⱼ)₂`, `sD = (Dⱼ/πⱼ)₂`, `cm1 = χ(-1)`,
`g = g(χ^{-e})`. Then `E² = z^e (-1)^{tⱼ} εⱼ`: `z² sD` at `e = 2` (where `(-1)^{tⱼ} = sD`, `εⱼ = 1`) and `-z^e sD`
at odd `e` (`tⱼ = 1`, `εⱼ = sD`).

* `tate_3_2_6_2`: `E = Φ^u(πⱼ) τ/|τ|`, the conductor being `πⱼ` and `n_v = 0` [Tate (3.2.6.2)], with `|τ|² = p`;
* `hecke_tame`: `Φ^u(πⱼ) = (πⱼ/|πⱼ|) κ(πⱼ)` and `κ(πⱼ)² = s1`, by the tame formula [Neukirch V (3.4)];
* `trace_split`: `τ = ξ(-a) g(χ^{-e})` with `a = Tr πⱼ ≡ π̄ⱼ`, so `ξ(-a)² = s2^e`;
* `lemmaJ`: `g(χ^{-e})² = p, -χ(-1) π̄ √p, -χ(-1) π √p` at `e = 2, 1, 3` (`lemmaJ_gauss`, with `π √p = z p`), and
  `χ(-1) = (-1)^{(p-1)/4} = s2` (`lemmaJ_sign`, with Euler's criterion);
* `euler_m1`: `s1 = sD`, as `(-1/πⱼ)₂ = 1`. -/
theorem lemmaP_split (e : Nat) (he : e = 1 ∨ e = 2 ∨ e = 3) (E z zb kap Φu τ xa g absτ p pinv cm1 s1 s2 sD : R)
    (tate_3_2_6_2 : E * absτ = Φu * τ ∧ absτ * absτ = p) (hp : p * pinv = 1)
    (hecke_tame : Φu = z * kap ∧ kap * kap = s1)
    (trace_split : τ = xa * g ∧ xa * xa = s2 ^ e)
    (lemmaJ : g * g = (if e = 2 then p else if e = 1 then -cm1 * zb * p else -cm1 * z * p) ∧ cm1 = s2)
    (euler_m1 : s1 = sD) (hs2 : s2 * s2 = 1) (hz : z * zb = 1) :
    E * E = z ^ e * (if e = 2 then sD else -sD) := by
  obtain ⟨hE, hτ⟩ := tate_3_2_6_2
  obtain ⟨hΦ, hk⟩ := hecke_tame
  obtain ⟨hτs, hx⟩ := trace_split
  obtain ⟨hg, hc⟩ := lemmaJ
  have key : E * E * p = z * z * sD * s2 ^ e * (g * g) := by
    rw [← hτ]
    have : E * absτ * (E * absτ) = Φu * τ * (Φu * τ) := by rw [hE]
    have h2 : Φu * τ * (Φu * τ) = z * z * (kap * kap) * (xa * xa) * (g * g) := by rw [hΦ, hτs]; grind
    rw [h2, hk, hx, euler_m1] at this
    grind
  have hEE : E * E = E * E * p * pinv := by rw [Semiring.mul_assoc, hp, Semiring.mul_one]
  rw [hEE, key, hg, hc]
  rcases he with rfl | rfl | rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind
  · simp only [↓reduceIte]
    grind
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind

/-- **Lemma P at an inert `πⱼ = -q`**, exponent `e ∈ {1, 2, 3}`: `E² = sD = (Dⱼ/πⱼ)₂`, which is
`(-1)^e (-1)^{tⱼ} εⱼ` as in `lemmaP_split`, with `πⱼ/|πⱼ| = -1`.

* `tate_3_2_6_2`: `E = Φ^u(πⱼ) τ/|τ|`, with `|τ|² = q²`;
* `hecke_tame`: `Φ^u(πⱼ) = -κ(πⱼ)` and `κ(πⱼ)² = s1 = ((-1)^e (-Dⱼ)/πⱼ)₂`;
* `trace_inert`: `τ = q ξ^{-1}(i)`, as `ξ` is trivial on `𝔽_q^*` and the trace vanishes on `i 𝔽_q`, and
  `ξ(i)² = (i/πⱼ)₂^e = 1`;
* `euler_m1`: `s1 = sD`, as `(-1/πⱼ)₂ = 1`. -/
theorem lemmaP_inert (e : Nat) (he : e = 1 ∨ e = 2 ∨ e = 3) (E kap Φu τ xi absτ q qinv s1 sD : R)
    (tate_3_2_6_2 : E * absτ = Φu * τ ∧ absτ * absτ = q * q) (hq : q * qinv = 1)
    (hecke_tame : Φu = -kap ∧ kap * kap = s1)
    (trace_inert : τ = q * xi ∧ xi * xi = 1)
    (euler_m1 : s1 = sD) :
    E * E = (-1 : R) ^ e * (if e = 2 then sD else -sD) := by
  obtain ⟨hE, hτ⟩ := tate_3_2_6_2
  obtain ⟨hΦ, hk⟩ := hecke_tame
  obtain ⟨hτs, hx⟩ := trace_inert
  have key : E * E * (q * q) = sD * (q * q) := by
    rw [← hτ]
    have : E * absτ * (E * absτ) = Φu * τ * (Φu * τ) := by rw [hE]
    have h2 : Φu * τ * (Φu * τ) = (kap * kap) * (xi * xi) * (q * q) := by rw [hΦ, hτs]; grind
    rw [h2, hk, hx, euler_m1] at this
    grind
  have hEE : E * E = E * E * (q * q) * (qinv * qinv) := by
    have : q * q * (qinv * qinv) = 1 := by grind
    rw [Semiring.mul_assoc, this, Semiring.mul_one]
  have hs : sD = sD * (q * q) * (qinv * qinv) := by
    have : q * q * (qinv * qinv) = 1 := by grind
    rw [Semiring.mul_assoc, this, Semiring.mul_one]
  rw [hEE, key, ← hs]
  rcases he with rfl | rfl | rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind
  · simp only [↓reduceIte]
    grind
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind

/-! ## Proposition Q -/

theorem onOdd_mul (odd : Nat → Bool) (j : Nat) (x y : R) : onOdd odd j (x * y) = onOdd odd j x * onOdd odd j y := by
  unfold onOdd
  split <;> grind

theorem prod_sq_one (k : Nat) (f : Nat → R) (h : ∀ j, f j * f j = 1) : prod k f * prod k f = 1 := by
  rw [← prod_mul]
  rw [prod_congr (g := fun _ => (1 : R)) (fun j _ => h j)]
  exact prod_one k

/-- **Proposition Q, first claim.** For `D = u Π_{j < k} πⱼ^{eⱼ}`: `E j = e_{πⱼ}(Φ_D)`, `eq = e_𝔮(Φ_D)`,
`z j = πⱼ/|πⱼ|` and `zb j` its conjugate, `u = i^m ζ₈^n = u/|u|` and `ub` its conjugate, `Dbar = D̄/|D|`,
`sgnT j = (-1)^{tⱼ}`, `eps j = (Dⱼ/πⱼ)₂`, `sU j = (u/πⱼ)₂`, `s l j = (π_l/πⱼ)₂`, `sUP = (u, P)_{𝔮,2}`,
`sgnC = (-1)^{log₂ c + k}`, and `odd j` says `eⱼ` is odd. Then (127) in the page's form
`W² D̄/|D| = -(-1)^{Σ tⱼ + log₂ c + k}` holds if and only if `e_𝔮(Φ_D)² = i^m ζ₈^n (u, P)_{𝔮,2} (-1)^{log₂ c + k}`.

* `tate_W`: `W = i e_𝔮 Π e_{πⱼ}`, as in the proof of Proposition T [Tate (3.5.4)];
* `lemmaP`: Lemma P at each `πⱼ` (`lemmaP_split`, `lemmaP_inert`);
* `phase_D`: `D̄/|D| = ū Π (π̄ⱼ/|πⱼ|)^{eⱼ}`;
* `residues`: `(Dⱼ/πⱼ)₂ = (u/πⱼ)₂ Π_{l ≠ j} (π_l/πⱼ)₂^{e_l}`, where the factors with even `e_l` are 1;
* `pairs_trivial`: `(π_l/πⱼ)₂ (πⱼ/π_l)₂ = (π_l, πⱼ)_{𝔮,2} = 1`, by the product formula [Neukirch VI (8.1)], the
  tame formula, and `primary_pairs`;
* `bimult_u`: `Π_{eⱼ odd} (u, πⱼ)_{𝔮,2} = (u, P)_{𝔮,2}`, with `(u/πⱼ)₂ = (u, πⱼ)_{𝔮,2}` by the same formulas.

Weaker than the page: the local constants are elements of `R`, not computed from `Φ_D`, and the second claim,
that both sides depend only on `m`, `n` and `P` mod 32, is not formalized here (`Quartic` works on those
classes). -/
theorem propQ (k : Nat) (odd : Nat → Bool) (ex : Nat → Nat) (W I eq u ub sUP sgnC Dbar : R)
    (E z zb sgnT eps sU : Nat → R) (s : Nat → Nat → R) (hI : I * I = -1)
    (tate_W : W = I * eq * prod k E)
    (lemmaP : ∀ j, j < k → E j * E j = z j ^ ex j * sgnT j * onOdd odd j (eps j))
    (phase_D : Dbar = ub * prod k (fun j => zb j ^ ex j))
    (hz : ∀ j, z j * zb j = 1) (hu : u * ub = 1) (sgnT_sq : ∀ j, sgnT j * sgnT j = 1)
    (residues : ∀ j, j < k →
      onOdd odd j (eps j) = onOdd odd j (sU j * prod k (fun l => if l = j then 1 else onOdd odd l (s l j))))
    (pairs_trivial : ∀ j l, l < j → j < k → s l j * s j l = 1)
    (bimult_u : prod k (fun j => onOdd odd j (sU j)) = sUP)
    (hsUP : sUP * sUP = 1) :
    (W * W * Dbar = -prod k sgnT * sgnC) ↔ eq * eq = u * sUP * sgnC := by
  -- the product of the symbols over odd exponents is `(u, P)_{𝔮,2}`
  have hpairs : prod k (fun j => onOdd odd j (prod j (fun l => onOdd odd l (s l j * s j l)))) = 1 := by
    rw [prod_congr (g := fun _ => (1 : R)) (fun j hj => by
      rw [prod_congr (g := fun _ => (1 : R)) (fun l hl => by
          simp only [pairs_trivial j l hl hj]; unfold onOdd; split <;> rfl),
        prod_one]
      unfold onOdd
      split <;> rfl)]
    exact prod_one k
  have heps : prod k (fun j => onOdd odd j (eps j)) = sUP := by
    rw [prod_congr (fun j hj => residues j hj)]
    simp only [onOdd_mul]
    rw [prod_mul, bimult_u, pairs_symbol, hpairs, Semiring.mul_one]
  -- `W² D̄/|D| = -e_𝔮² ū Π (-1)^{tⱼ} (u, P)_{𝔮,2}`
  have hE : prod k E * prod k E * prod k (fun j => zb j ^ ex j)
      = prod k sgnT * prod k (fun j => onOdd odd j (eps j)) := by
    rw [← prod_mul, ← prod_mul, ← prod_mul]
    apply prod_congr
    intro j hj
    rw [lemmaP j hj]
    have : z j ^ ex j * zb j ^ ex j = 1 := by rw [← CommSemiring.mul_pow, hz, Semiring.one_pow]
    grind
  have hW : W * W * Dbar = -(eq * eq * ub * prod k sgnT * sUP) := by
    rw [tate_W, phase_D, ← heps]
    have : I * eq * prod k E * (I * eq * prod k E) * (ub * prod k (fun j => zb j ^ ex j))
        = I * I * (eq * eq * ub) * (prod k E * prod k E * prod k (fun j => zb j ^ ex j)) := by grind
    rw [this, hE, hI]
    grind
  have hT := prod_sq_one k sgnT sgnT_sq
  rw [hW]
  constructor
  · intro h
    have h1 : eq * eq * ub * sUP = sgnC := by
      have : prod k sgnT * (eq * eq * ub * prod k sgnT * sUP) = prod k sgnT * (prod k sgnT * sgnC) := by
        rw [show eq * eq * ub * prod k sgnT * sUP = -(-(eq * eq * ub * prod k sgnT * sUP)) by grind, h]
        grind
      grind
    calc eq * eq = eq * eq * (ub * u) * (sUP * sUP) := by rw [CommSemiring.mul_comm ub u, hu, hsUP]; grind
      _ = u * sUP * (eq * eq * ub * sUP) := by grind
      _ = u * sUP * sgnC := by rw [h1]
  · intro h
    rw [h]
    have : u * sUP * sgnC * ub * prod k sgnT * sUP = (u * ub) * (sUP * sUP) * prod k sgnT * sgnC := by grind
    rw [this, hu, hsUP]
    grind

/-! ## The finite part of `pairs_trivial` -/

/-- **The pairs of primary units.** For the quadratic symbol `Q` at `𝔮` with the properties of `Symbol2`, the
symbol of any two primary units is 1: `quartic_root.py`'s check at the 64 pairs of classes mod 8, which covers all
primary units as `1 + 8𝒪 ⊂ K_𝔮^{*2}`. Here `c` codes `c % 8 + (c / 8) i`. -/
theorem primary_pairs (Q : RootRam.F1.Symbol2) (c c' : Nat) (hc : c < 64) (hc' : c' < 64)
    (hp : RootRam.kOf (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int)) = 0 ∧ (c % 8 + c / 8) % 2 = 1)
    (hp' : RootRam.kOf (((c' % 8 : Nat) : Int), ((c' / 8 : Nat) : Int)) = 0 ∧ (c' % 8 + c' / 8) % 2 = 1) :
    RootRam.symOf RootRam.K1 RootRam.F1 (1, 1) Q.hb (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int))
      (((c' % 8 : Nat) : Int), ((c' / 8 : Nat) : Int)) = 0 := by
  have hd : RootRam.F1.dataOK = true := by
    have := RootRam.data1
    simp only [Bool.and_eq_true] at this
    exact this.1
  rw [RootRam.symOf_eq RootRam.K1 RootRam.F1 (1, 1) hd Q]
  have h := Quartic.primary_sq
  rw [List.all_eq_true] at h
  have h1 := h c (List.mem_filter.2 ⟨List.mem_range.2 hc, by simp only [hp.1, hp.2, beq_self_eq_true, Bool.and_self]⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 c' (List.mem_range.2 hc')
  simp only [hp'.1, hp'.2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact h2

end ThetaLaws.Congruences.PropQ
