import ThetaLaws.Weights.Dv

/-!
# The finite algebra of `proofs/weights-2-adic.md`

The measure of Hida–Tilouine at `p = 2` enters as hypotheses: `HidaTilouineIE` packages Theorem A, Lemma 1 and
the characters `η_t` of Lemma 2 as the inclusion–exclusion they give, and `HidaTilouineTwistIE` does the same for
the twist by `ψ^n`. Valuations are `Dv 2 m` in any commutative ring, standing for `𝔇`.
-/

namespace ThetaLaws.Weights.TwoAdic

open Lean.Grind ThetaLaws.Weights

variable {α : Type} [CommRing α]

/-! ## Lemma 2 (a): the floors -/

/-- **Hypothesis**, standing for Hida–Tilouine, *Anti-cyclotomic Katz p-adic L-functions and congruence modules*,
Ann. Sci. ÉNS 26 (1993), Theorem 5.1 and (5.6a) at `p = 2`
([numdam](https://www.numdam.org/article/ASENS_1993_4_26_2_189_0.pdf)), with Lemma 1 of
`proofs/weights-2-adic.md`. For a character `λ` with `|S|` odd primes in its conductor, `Y λ` is its integral
against `μ_{𝔠_S}`. The integral of `λ_∅ ∏_t (1 - η̂_t)`, which lies in `2^{|S|} 𝔇`, is
`Y λ + Σ_{T ⊊ S} coef_T ⋅ Y λ_T`, where `λ_T` has `|T|` primes and `coef_T = ± ∏_{t ∉ T} (1 - λ_T(t))` has
`v ≥ |S ∖ T|`. `terms λ` lists the pairs `(coef_T, λ_T)`. -/
structure HidaTilouineIE (α Λ : Type) [CommRing α] where
  size : Λ → Nat
  Y : Λ → α
  terms : Λ → List (α × Λ)
  term_size : ∀ l, ∀ t ∈ terms l, size t.2 < size l
  term_coef : ∀ l, ∀ t ∈ terms l, Dv (2 : α) (size l - size t.2) t.1
  sum : ∀ l, Dv (2 : α) (size l) (Y l + ((terms l).map (fun t => t.1 * Y t.2)).sum)

/-- **Lemma 2 (a)**: `v(Y(λ)) ≥ |S|`, by induction on `|S|` -/
theorem HidaTilouineIE.floor {Λ : Type} (H : HidaTilouineIE α Λ) : ∀ l, Dv (2 : α) (H.size l) (H.Y l) := by
  intro l
  induction hs : H.size l using Nat.strongRecOn generalizing l with
  | ind s ih =>
    have hsum := H.sum l
    have hterms : Dv (2 : α) (H.size l) (((H.terms l).map (fun t => t.1 * H.Y t.2)).sum) := by
      apply Dv.list_sum
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have h1 := H.term_size l t ht
      have := Dv.mul (H.term_coef l t ht) (ih (H.size t.2) (hs ▸ h1) t.2 rfl)
      rwa [show H.size l - H.size t.2 + H.size t.2 = H.size l by omega] at this
    have := Dv.sub hsum hterms
    rw [show H.Y l + ((H.terms l).map (fun t => t.1 * H.Y t.2)).sum -
      ((H.terms l).map (fun t => t.1 * H.Y t.2)).sum = H.Y l by grind] at this
    exact hs ▸ this

/-! ## Lemma 2 (b): the congruences -/

/-- **Hypothesis**, standing for the same theorem of Hida–Tilouine applied to `λ ψ^n`: `Yt λ = Y(λψ^n)`, and the
integral of `λ_∅ (ψ̂^n - 1) ∏_t (1 - η̂_t)`, in `2^{|S| + c} 𝔇` with `c = v₂(n) + 1` (Lemma 0 gives
`v(ψ̂^n - 1) ≥ v₂(n) + 2`), is `Yt λ - Y λ + Σ_{T ⊊ S} (a'_T Yt λ_T - a_T Y λ_T)`. Here `a_T`, `a'_T` are the
Euler products of `λ_T` and `λ_T ψ^n` outside `T`; `Dv.prod_sub_prod` gives their bound
`v(a'_T - a_T) ≥ |S ∖ T| - 1 + (v₂(n) + 2)` from the factors. -/
structure HidaTilouineTwistIE (α Λ : Type) [CommRing α] extends HidaTilouineIE α Λ where
  c : Nat
  Yt : Λ → α
  tterms : Λ → List (α × α × Λ)
  tterm_size : ∀ l, ∀ t ∈ tterms l, size t.2.2 < size l
  tterm_a : ∀ l, ∀ t ∈ tterms l, Dv (2 : α) (size l - size t.2.2) t.1
  tterm_a' : ∀ l, ∀ t ∈ tterms l, Dv (2 : α) (size l - size t.2.2) t.2.1
  tterm_diff : ∀ l, ∀ t ∈ tterms l, Dv (2 : α) (size l - size t.2.2 + c) (t.2.1 - t.1)
  tsum : ∀ l, Dv (2 : α) (size l + c)
    (Yt l - Y l + ((tterms l).map (fun t => t.2.1 * Yt t.2.2 - t.1 * Y t.2.2)).sum)

/-- **Lemma 2 (b)**: `v(Y(λψ^n) - Y(λ)) ≥ |S| + v₂(n) + 1` -/
theorem HidaTilouineTwistIE.congr {Λ : Type} (H : HidaTilouineTwistIE α Λ) :
    ∀ l, Dv (2 : α) (H.size l + H.c) (H.Yt l - H.Y l) := by
  intro l
  induction hs : H.size l using Nat.strongRecOn generalizing l with
  | ind s ih =>
    have hsum := H.tsum l
    have hterms : Dv (2 : α) (H.size l + H.c)
        (((H.tterms l).map (fun t => t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2)).sum) := by
      apply Dv.list_sum
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have h1 := H.tterm_size l t ht
      have e : H.size l - H.size t.2.2 + (H.size t.2.2 + H.c) = H.size l + H.c := by omega
      have e' : H.size l - H.size t.2.2 + H.c + H.size t.2.2 = H.size l + H.c := by omega
      rw [show t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2 =
        t.2.1 * (H.Yt t.2.2 - H.Y t.2.2) + (t.2.1 - t.1) * H.Y t.2.2 by grind]
      refine Dv.add ?_ ?_
      · have := Dv.mul (H.tterm_a' l t ht) (ih (H.size t.2.2) (hs ▸ h1) t.2.2 rfl)
        rwa [e] at this
      · have := Dv.mul (H.tterm_diff l t ht) (H.floor t.2.2)
        rwa [e'] at this
    have := Dv.sub hsum hterms
    rw [show H.Yt l - H.Y l + ((H.tterms l).map (fun t => t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2)).sum -
      ((H.tterms l).map (fun t => t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2)).sum = H.Yt l - H.Y l by grind] at this
    exact hs ▸ this

/-- the bound that `HidaTilouineTwistIE.tterm_diff` asks, from the Euler factors: `±∏_{t ∉ T}` of factors
`1 - λ_T(t)` and `1 - λ_Tψ^n(t)` with `v ≥ 1` and `v(difference) ≥ v₂(n) + 2 = c + 1` gives
`v(a'_T - a_T) ≥ |S ∖ T| + c` -/
theorem euler_diff {c : Nat} (sgn : α) (l : List (α × α)) (hl : l ≠ []) (h : ∀ t ∈ l,
    Dv (2 : α) 1 t.1 ∧ Dv (2 : α) 1 t.2 ∧ Dv (2 : α) (c + 1) (t.2 - t.1)) :
    Dv (2 : α) (l.length + c) (sgn * (l.map Prod.snd).prod - sgn * (l.map Prod.fst).prod) := by
  have := Dv.mul_left sgn (Dv.prod_sub_prod l hl h)
  have hlen : 1 ≤ l.length := by cases l with | nil => exact absurd rfl hl | cons _ _ => simp
  rw [show l.length - 1 + (c + 1) = l.length + c by omega] at this
  rwa [show sgn * ((l.map Prod.snd).prod - (l.map Prod.fst).prod) =
    sgn * (l.map Prod.snd).prod - sgn * (l.map Prod.fst).prod by grind] at this

/-! ## Theorem 1, (134), (135) -/

/-- **Theorem 1** at the level of the measure: with `|S| = k + e` and `c = b = v₂(j' - j) + 1`, the twisted value
`Y_{j'}(u') = Y(λ_{u,j} ψ^{j'-j})` and `Y_j(u)` satisfy the floor `v ≥ k + e`, and their valuations agree below
`k + e + b`: `min(v(Y_{j'}(u')), k + e + b) = min(v(Y_j(u)), k + e + b)` -/
theorem theorem1 {Λ : Type} (H : HidaTilouineTwistIE α Λ) (l : Λ) :
    Dv (2 : α) (H.size l) (H.Y l) ∧ ∀ m, m ≤ H.size l + H.c → (Dv (2 : α) m (H.Yt l) ↔ Dv (2 : α) m (H.Y l)) :=
  ⟨H.floor l, fun _ hm => Dv.agree (H.congr l) hm⟩

/-- **(134)** and **(135)**: at `j' - j = 1`, `b = v₂(1) + 1 = 1`, so `δ_{j'}(-u) ≥ 1 ⟺ δ_j(u) ≥ 1`, that is
`δ_{j'}(-u) = 0 ⟺ δ_j(u) = 0`, read at `m = k + e + 1` -/
theorem delta_one {Λ : Type} (H : HidaTilouineTwistIE α Λ) (hc : H.c = 1) (l : Λ) :
    Dv (2 : α) (H.size l + 1) (H.Yt l) ↔ Dv (2 : α) (H.size l + 1) (H.Y l) :=
  (theorem1 H l).2 _ (by rw [hc]; omega)

/-- the bookkeeping of Theorem 1: with Lemma 3 (`v(X_j) = v(Y_j) + j + 1 - v(E_j)`, `v(E_0) = g + m`,
`v(E_j) = 0` at `j ≥ 1`) and Lemma E (`f_u = 1 + e - g`), `δ_j(u) + [j = 0] m = v(Y_j) - (k + e)` -/
theorem delta_eq (vX vY vE F f k e g m j : Int)
    (hX : vX = vY + j + 1 - vE) (hE : vE = if j = 0 then g + m else 0)
    (hF : F = if j = 0 then k + f else k + j + 1 + e) (hf : f = 1 + e - g) :
    vX - F + (if j = 0 then m else 0) = vY - (k + e) := by
  by_cases h : j = 0
  · simp only [h, ite_true] at hE hF ⊢; omega
  · simp only [h, ite_false] at hE hF ⊢; omega

/-! ## Lemma 0 -/

theorem int_mod_eight (x : Int) : ∃ q r, x = 8 * q + r ∧ 0 ≤ r ∧ r < 8 :=
  ⟨x / 8, x % 8, by omega, by omega, by omega⟩

/-- **Lemma 0**, the residues: an odd `β` has `β² ≡ 1 (mod 8)`, and an odd `N` has `χ₋₄(N) N ≡ 1 (mod 4)`, so
`χ₋₄(N) N⁻¹ ≡ 1 (mod 4)` -/
theorem lemma0 (x : Int) (hx : x % 2 = 1) :
    (x * x) % 8 = 1 ∧ ((if x % 4 = 1 then 1 else -1) * x) % 4 = 1 := by
  obtain ⟨q, r, rfl, h0, h8⟩ := int_mod_eight x
  have e : (8 * q + r) * (8 * q + r) = 8 * (8 * q * q + 2 * r * q) + r * r := by grind
  have : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by split <;> omega⟩

/-! ## Lemma 3 -/

/-- **Lemma 3**, `(4/7)^j (7/16)^{j+1/2} = √7 ⋅ 4^{-j-1}`, squared and cleared of denominators -/
theorem lemma3_const (j : Nat) : 4 ^ (2 * j) * 7 ^ (2 * j + 1) * 4 ^ (2 * j + 2) = 7 * 7 ^ (2 * j) * 16 ^ (2 * j + 1) := by
  rw [show (16 : Nat) = 4 ^ 2 from rfl, ← Nat.pow_mul, Nat.pow_succ 7, Nat.mul_comm (7 ^ (2 * j)) 7]
  rw [Nat.mul_assoc, Nat.mul_comm (7 * 7 ^ (2 * j)), ← Nat.mul_assoc, ← Nat.pow_add]
  rw [show 2 * j + (2 * j + 2) = 2 * (2 * j + 1) by omega]
  exact Nat.mul_comm _ _

/-- **Lemma 3**, the local factor at 2: `v(W_p(λ')) = -a + a(j + 1) + a/2 = a(j + 1/2)`, doubled; with `a + b = h`,
`v(W_p(λ) W_p(λ*)) = (2j + 1) h/2` -/
theorem lemma3_wp (a b h j : Int) (hab : a + b = h) :
    2 * (-a + a * (j + 1)) + a = a * (2 * j + 1) ∧
      (a * (2 * j + 1)) + (b * (2 * j + 1)) = (2 * j + 1) * h := by
  constructor
  · grind
  · rw [← hab]; grind

/-- **Lemma 3**, the assembly: the doubled valuations of the product give `v(X_j) = v(Y_j) + j + 1 - v(E_j)` -/
theorem lemma3_val (vX vY vE j w : Int) (h : 2 * vY = 2 * vX + 2 * vE - 2 * j - 2 + w - w) :
    vX = vY + j + 1 - vE := by omega

/-- the ring `ℤ[z₇]`, `z₇² = z₇ - 2`, as pairs `a + b z₇` -/
def zmul (x y : Int × Int) : Int × Int := (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- the norm `N(a + b z₇) = a² + ab + 2b²` -/
def znorm (x : Int × Int) : Int := x.1 * x.1 + x.1 * x.2 + 2 * x.2 * x.2

/-- the conjugate, `z̄₇ = 1 - z₇` -/
def zconj (x : Int × Int) : Int × Int := (x.1 + x.2, -x.2)

/-- **Lemma 3**, `N_𝔮 = N(1 ∓ z₇) ∈ {2, 4}`, so `v₂(N_𝔮) = 1 + [N_𝔮 = 4]`; also `z₇ z̄₇ = 2` -/
theorem lemma3_norms : znorm (1, -1) = 2 ∧ znorm (1, 1) = 4 ∧ zmul (0, 1) (zconj (0, 1)) = (2, 0) := by decide

/-- **Lemma 3**, `v(E_0) = g + m`: the sum of `v₂(N_𝔮) = 1 + [N_𝔮 = 4]` over the good primes -/
theorem lemma3_vE0 (L : List Nat) (hL : ∀ n ∈ L, n = 2 ∨ n = 4) :
    (L.map (fun n => if n = 4 then 2 else 1)).sum = L.length + L.countP (fun n => n = 4) := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
    rw [ih (fun m hm => hL m (by simp [hm]))]
    rcases hL n (by simp) with rfl | rfl <;> simp <;> omega

/-! ## Lemma E: `f_u = 1 + e - g` -/

/-- digits of `ℤ₂` kept -/
def M2 : Nat := 1024

/-- the root of `x² - x + 2` in `ℤ₂` of valuation 1, mod `2^10`, by `x ↦ x² + 2` from 2, as in units.py -/
def rootZ7 : Nat := Nat.repeat (fun r => (r * r + 2) % M2) 20 2

theorem rootZ7_root : (rootZ7 * rootZ7 + 2) % M2 = rootZ7 % M2 ∧ rootZ7 % 2 = 0 := by decide

/-- the 2-adic valuation, with fuel -/
def v2f : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x ≠ 0 ∧ x % 2 = 0 then v2f fuel (x / 2) + 1 else 0

/-- `ℚ₂(√x)/ℚ₂` unramified: even valuation and unit part `≡ 1 (mod 4)` -/
def unram (x : Nat) : Bool := let a := v2f 10 x; a % 2 == 0 && (x / 2 ^ a) % 4 == 1

/-- the conductor exponent of `t ↦ (x, t)₂`: 3 at odd valuation, else 0 or 2 by the unit part mod 4 -/
def condExp (x : Nat) : Nat := let a := v2f 10 x; if a % 2 = 1 then 3 else if (x / 2 ^ a) % 4 = 1 then 0 else 2

/-- `u = (-1)^{e₁} z₇^{e₂} z̄₇^{e₃} √-7^{e₄}` read at the place `z₇` (`val = 1`) or `z̄₇` (`val = 0`), mod `2^10` -/
def unitAt (val : Nat) (ex : Nat × Nat × Nat × Nat) : Nat :=
  let z := if val = 1 then rootZ7 else (1 + M2 - rootZ7) % M2
  let gens := [M2 - 1, z, (1 + M2 - z) % M2, (2 * z + M2 - 1) % M2]
  let exs := [ex.1, ex.2.1, ex.2.2.1, ex.2.2.2]
  ((gens.zip exs).map (fun p => p.1 ^ p.2 % M2)).foldl (fun a b => a * b % M2) 1

/-- `g`, the number of places over 2 where `ε_u` is unramified -/
def gOf (ex : Nat × Nat × Nat × Nat) : Int :=
  (if unram (unitAt 1 ex) then 1 else 0) + (if unram (unitAt 0 ex) then 1 else 0)

/-- `e` of (134): 1 where `v_{√-7}(u) + k₃` is even -/
def eOf (ex : Nat × Nat × Nat × Nat) (k3odd : Nat) : Int := if (ex.2.2.2 + k3odd) % 2 = 0 then 1 else 0

/-- **Data**, the table of (123) in `docs/cm4.md`: `f_u` at `k₃` even and odd, with `u` as exponents of
`(-1, z₇, z̄₇, √-7)` and `2 = z₇ z̄₇`, the conjugate rows written out; the same 32 values as units.py -/
def fUTable : List ((Nat × Nat × Nat × Nat) × Int × Int) :=
  [((0, 0, 0, 0), 0, -1), ((1, 0, 0, 0), 2, 1), ((0, 1, 1, 0), 2, 1), ((1, 1, 1, 0), 2, 1),
   ((0, 0, 0, 1), 0, 1), ((1, 0, 0, 1), 0, 1), ((0, 1, 0, 0), 2, 1), ((0, 0, 1, 0), 2, 1),
   ((1, 1, 0, 0), 1, 0), ((1, 0, 1, 0), 1, 0), ((0, 1, 0, 1), 1, 2), ((1, 0, 1, 1), 1, 2),
   ((1, 1, 0, 1), 0, 1), ((0, 0, 1, 1), 0, 1), ((0, 1, 1, 1), 1, 2), ((1, 1, 1, 1), 1, 2)]

/-- **Lemma E**: `f_u = 1 + e - g` at all 16 units and both parities, with `g` and `e` recomputed here and `f_u`
from the table of (123) -/
theorem lemmaE : fUTable.all (fun x => x.2.1 == 1 + eOf x.1 0 - gOf x.1 && x.2.2 == 1 + eOf x.1 1 - gOf x.1) = true := by
  decide

/-- **Lemma 6**, the conductor parities: the exponents of `ε_u` and `ε_{-u}` agree mod 2 at both places over 2 -/
theorem lemma6_parity : fUTable.all (fun x => [1, 0].all (fun val =>
    condExp (unitAt val x.1) % 2 == condExp ((M2 - unitAt val x.1) % M2) % 2)) = true := by
  decide

/-! ## The display after (137) -/

/-- **Proposition 2**, the units `ᾱ(1 - α) (mod 8)` at `α = ±z₇` in `K_{z₇}`: 1 where `N_𝔮 = 2`, 3 where `N_𝔮 = 4` -/
theorem prop2_units : ((1 + M2 - rootZ7) * (1 + M2 - rootZ7)) % 8 = 1 ∧
    ((rootZ7 + M2 - 1) * (1 + rootZ7)) % 8 = 3 := by decide

/-- the factor of `E_0` at a good `𝔮`: with `αᾱ = 2` and `N = (1 - α)(1 - ᾱ)`, `(2 - α) ᾱ (1 - α) = -2N`, so
`1 - α/2 = -N/(ᾱ(1 - α))` and `(1 - α/2)/2 = -(N/2)/(ᾱ(1 - α))` -/
theorem e0_factor {β : Type} [CommRing β] (a ab N : β) (h2 : a * ab = 2) (hN : N = (1 - a) * (1 - ab)) :
    (2 - a) * ab * (1 - a) = -(2 * N) := by
  subst hN; grind

/-- the display of the page, `1 - α/2 = -(N_𝔮/2)/(ᾱ(1 - α))`, is off by a factor 2: at `α = z₇`,
`(2 - α) ᾱ (1 - α) = -4`, while it would need `-N_𝔮 = -2` -/
theorem e0_factor_page_false :
    zmul (zmul ((2, -1) : Int × Int) (zconj (0, 1))) (1, -1) = (-4, 0) ∧ znorm (1, -1) = 2 := by
  decide

/-- `E_0/2^g ≡ ±6^m (mod 2^{m+3})`: a product of `n_𝔮 u_𝔮` with `n_𝔮 = N_𝔮/2 ∈ {1, 2}` and `u_𝔮 ≡ 1, 3 (mod 8)`
as `n_𝔮 = 1, 2`. With `u⁻¹ ≡ u (mod 8)` for odd `u` (Lemma 0), this is the page's `±3^m ∏ N_𝔮/2` -/
theorem e0_residue : ∀ L : List (Int × Int), (∀ x ∈ L, (x.1 = 1 ∧ x.2 % 8 = 1) ∨ (x.1 = 2 ∧ x.2 % 8 = 3)) →
    (2 : Int) ^ (L.countP (fun x => x.1 = 2) + 3) ∣ (L.map (fun x => x.1 * x.2)).prod - 6 ^ (L.countP (fun x => x.1 = 2))
  | [], _ => by decide
  | x :: L, h => by
    obtain ⟨c, hc⟩ := e0_residue L (fun y hy => h y (by simp [hy]))
    generalize hm : L.countP (fun x => x.1 = 2) = m at hc
    generalize hP : (L.map (fun x => x.1 * x.2)).prod = P at hc
    have hprod : ((x :: L).map (fun x => x.1 * x.2)).prod = x.1 * x.2 * P := by
      rw [List.map_cons, List.prod_cons, hP]
    have h6 : P = 6 ^ m + 2 ^ (m + 3) * c := by omega
    have e6 : ∀ m : Nat, (6 : Int) ^ m = 2 ^ m * 3 ^ m := by
      intro m; induction m with
      | zero => decide
      | succ m ih => rw [Semiring.pow_succ, ih, Semiring.pow_succ, Semiring.pow_succ]; grind
    have e3 : (2 : Int) ^ (m + 3) = 2 ^ m * 8 := by
      rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ]; grind
    rcases h x (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hcnt : (x :: L).countP (fun x => x.1 = 2) = m := by rw [List.countP_cons, hm]; simp [h1]
      rw [hcnt, hprod, h1]
      obtain ⟨w, hw⟩ : ∃ w, x.2 = 1 + 8 * w := ⟨x.2 / 8, by omega⟩
      refine ⟨(3 ^ m + 8 * c) * w + c, ?_⟩
      rw [hw, h6, e6, e3]; grind
    · have hcnt : (x :: L).countP (fun x => x.1 = 2) = m + 1 := by rw [List.countP_cons, hm]; simp [h1]
      rw [hcnt, hprod, h1]
      obtain ⟨w, hw⟩ : ∃ w, x.2 = 3 + 8 * w := ⟨x.2 / 8, by omega⟩
      refine ⟨(3 ^ m + 8 * c) * w + 3 * c, ?_⟩
      rw [hw, h6, show (2 : Int) ^ (m + 1 + 3) = 2 ^ m * 8 * 2 by
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, Semiring.pow_succ, e3],
        show (6 : Int) ^ (m + 1) = 2 ^ m * 3 ^ m * 6 by rw [Semiring.pow_succ, e6], e6, e3]
      grind

/-- at `(0, 2)`, `3^m ≡ ±1 (mod 4)`; at `(0, 4)`, `6^m ≡ ±2^m (mod 8)` for `m ≤ 2`, as `g ≤ 2` -/
theorem six_pow : (∀ m < 3, (3 ^ m % 4 = 1 ∨ 3 ^ m % 4 = 3)) ∧
    (∀ m < 3, (6 ^ m - 2 ^ m) % 8 = 0 ∨ (6 ^ m + 2 ^ m) % 8 = 0) := by decide

/-- at `j ≥ 1`, `b = v₂(j' - j) + 1 ≤ j'`: if `2^c ∣ d` with `1 ≤ d ≤ j'`, then `c + 1 ≤ j'`; so each factor
`1 - x` of `E_{j'}`, `v(x) = j'`, is `≡ 1 (mod 2^b)` -/
theorem b_le (c d j' : Nat) (hd : 1 ≤ d) (hdj : d ≤ j') (hc : 2 ^ c ∣ d) : c + 1 ≤ j' := by
  have h1 := Nat.le_of_dvd hd hc
  have h2 : c < 2 ^ c := Nat.lt_two_pow_self
  omega

end ThetaLaws.Weights.TwoAdic
