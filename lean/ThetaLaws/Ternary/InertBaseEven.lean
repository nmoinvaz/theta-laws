import ThetaLaws.Ternary.InertBaseSum
import ThetaLaws.Ternary.InertBaseTerm

/-!
# Theorem 6 of `inert-base.md`, Step 6 (a) to (e) of `inert-base-3.md`: even `k`

`M_c(i, j) = ℓ₂(D) + [α < 0] + Σ_{q ∈ T} Φ_q(D) + Φ_d(D)` with `Φ_d(D) = [(D, α)_{𝔓₁}(D, α)_{𝔓₂} = -1] + λ_d(ξ')[H ∉ 2E(ℚ_d)]`.
Everything is mod 2 (`Bool`), as in `InertBaseSum.lean`.

* Part 1, Step (b), the lift. `HypE` is `Hyp` of `InertBaseSum.lean` at even `k`: `ψ_d ≠ 0`, so there is no `T_d = inv_d M_d`
  at `d`, and `d ∉ B ∪ {p ∣ n}`. `hyp_moveD`: replacing `T_d` by `inv_d` gives a `Hyp` with `ψ_d = 0` and the sum
  `t + Φ_d(D)` in place of `t`, with `Φ_d = T_d + inv_d`. So `theorem2_places` and `corollary4` apply to it:
  - `theorem6_places`: `t = Σ_{p ∣ n} N_p + Φ₂ + Φ_∞ + Σ_{q ∈ T} Φ_q + Φ_d`, over any finite set of places;
  - `theorem6_one_q`: at one prime `q`, `n = 1`, with the terms of Theorem 3 and `λ_q = 1`: `κ` is the five terms of `corollary4`
    plus `Φ_d`.
* Part 2, Steps (c) to (e), the local term at `d`.
  - `PlaneHyp`, `td_value` (Step (c)): two isotropic lines `{0, u}`, `{0, l}` of a nondegenerate plane have `⟨u, l⟩ = 1`
    (`b_ul`), so `T_d = ⟨δ₂(H₀), ξ'_d⟩ = [H₀ ∉ 2E(ℚ_d)] · λ_d(ξ')`;
  - `inv_value` (Step (d)): `inv_d M_d = (D, α_{𝔓₁} N α_{𝔓₂})_{ℚ_d}` is `v_{𝔓₁}(α) + v_{𝔓₂}(α)` (mod 2), by the projection
    formula `(D, N y) = (D, y)` of `LHyp.vnm`;
  - `DHalf` (`E(ℚ_d)/2 = ⟨T₁⟩`, `T₁ ∉ 2E(ℚ_d)`, from `c_d = 2`), `DHalf.flip`: `[H + T₁ ∉ 2E] = ¬[H ∉ 2E]`;
  - `alignment` (Step (e)): with `PHyp` and `LHyp`, exchanging both primes (`ε`), or the half `H + T₁` with exchange of the prime
    over `w_a` only, leaves `Φ_d` unchanged, by Lemma 8 (`λ_d = 1` exactly where `v_{w_a}(ξ')` is odd, and `v_{w_b}`, `v_{w_a}`
    have the same parity);
  - `phi_d_value`: `T_d + inv_d = Φ_d(α)` of `InertBaseTerm.lean`.
* Part 3: `theorem6` joins them.
* Part 4: `modelE` meets every hypothesis of `HypE` with `Φ₂`, `Φ_∞`, `Φ_q`, `Φ_d` and `N_p` all 1, and `theorem6_model` applies `theorem6` to it
  with `modelK`, `modelP`, a hyperbolic plane and `ℤ/2`. Seven mutants fail: `mutant_no_d` (the old `theorem2` with no term at `d`),
  `mutant_psi_d` (`T_d = inv_d` forced, as at odd `k`), `mutant_no_N`, `mutant_recip`, `mutant_disj`, `mutant_noflip` (`T₁ ∈ 2E(ℚ_d)`: no
  flip of `[H ∉ 2E]`) and `mutant_same_line` (`U_d = Λ_d`: `b(u, u) = 0`).

Cited and not proved: reciprocity, the PS formula, the local values of Steps 2 to 5, `c_d = 2` and the triviality of `ξ_E` at `d`
(they enter as `DHalf`, as the nonzero classes of `LHyp`, and as `d ∉ B`), and the values of `LHyp`, `PHyp`.
-/

namespace ThetaLaws.Ternary.InertBaseEven

open ThetaLaws.Ternary.InertBaseSum ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertBaseLines
  ThetaLaws.Ternary.InertBaseTerm
open AGrp

/-! ## Part 1: the sum with a term at `d` -/

section Move

variable {ι : Type} [DecidableEq ι]

/-- the hypotheses of Theorem 2 at even `k`: `ψ_d ≠ 0`, so none at `d`, and `d` is neither in `B` nor a prime of `n` -/
structure HypE (U : List ι) (isP isB psi0 : ι → Bool) (d : ι) (T inv N : ι → Bool) (t : Bool) : Prop where
  nodup : U.Nodup
  d_mem : d ∈ U
  dB : isB d = false
  dP : isP d = false
  recip : ssum U inv = false
  ps : t = ssum U T
  disj : ∀ v ∈ U, isP v = true → isB v = true → False
  hpsi : ∀ v ∈ U, v ≠ d → psi0 v = true → T v = inv v
  hp : ∀ v ∈ U, isP v = true → T v = false ∧ inv v = N v
  hout : ∀ v ∈ U, isB v = false → isP v = false → v ≠ d → T v = false ∧ inv v = false

/-- `T` with its value at `d` replaced by `inv_d` -/
def moveD (T inv : ι → Bool) (d : ι) : ι → Bool := fun v => if v = d then inv d else T v

theorem phi_move_ne {T inv : ι → Bool} {d v : ι} (h : v ≠ d) : Phi (moveD T inv d) inv v = Phi T inv v := by
  simp [Phi, moveD, h]

theorem hyp_moveD {U : List ι} {isP isB psi0 : ι → Bool} {d : ι} {T inv N : ι → Bool} {t : Bool}
    (H : HypE U isP isB psi0 d T inv N t) :
    Hyp U isP isB (fun v => psi0 v || decide (v = d)) d (moveD T inv d) inv N (xor t (Phi T inv d)) where
  recip := H.recip
  ps := by
    have h1 : ssum U T = ssum U (fun v => xor (moveD T inv d v) (decide (v = d) && Phi T inv d)) := by
      apply ssum_congr
      intro v _
      by_cases e : v = d
      · subst e; simp [moveD, Phi]; cases T v <;> cases inv v <;> rfl
      · simp [moveD, e]
    rw [H.ps, h1, ssum_xor, ssum_point U H.nodup d H.d_mem (fun _ => Phi T inv d)]
    cases ssum U (moveD T inv d) <;> cases Phi T inv d <;> rfl
  disj := H.disj
  psi_d := by simp
  hpsi := by
    intro v hv hp
    by_cases e : v = d
    · subst e; simp [moveD]
    · have : psi0 v = true := by simpa [e] using hp
      simp [moveD, e, H.hpsi v hv e this]
  hp := by
    intro v hv hp
    have e : v ≠ d := fun e => by rw [e] at hp; rw [H.dP] at hp; exact Bool.noConfusion hp
    simp only [moveD, e, ↓reduceIte]
    exact H.hp v hv hp
  hout := by
    intro v hv hB hP e
    simp only [moveD, e, ↓reduceIte]
    exact H.hout v hv hB hP e

end Move

section Places

theorem isTwo_ne_d {v : Pl} (h : isTwo v = true) : v ≠ Pl.d := by
  intro e; subst e; simp [isTwo] at h

theorem isInf_ne_d {v : Pl} (h : isInf v = true) : v ≠ Pl.d := by
  intro e; subst e; simp [isInf] at h

theorem isQ_ne_d {v : Pl} (h : isQ v = true) : v ≠ Pl.d := by
  intro e; subst e; simp [isQ] at h

theorem isB_d : isB Pl.d = false := rfl

theorem isP_d : isP Pl.d = false := rfl

/-- **Step (b)**: `t = Σ_{p ∣ n} N_p + Φ₂ + Φ_∞ + Σ_{q ∈ T} Φ_q + Φ_d`, over any finite set of places -/
theorem theorem6_places {U : List Pl} {psi0 : Pl → Bool} {T inv N : Pl → Bool} {t : Bool}
    (H : HypE U isP isB psi0 Pl.d T inv N t) :
    t = xor (ssum U (fun v => isP v && N v))
      (xor (ssum U (fun v => isTwo v && Phi T inv v))
        (xor (ssum U (fun v => isInf v && Phi T inv v))
          (xor (ssum U (fun v => isQ v && Phi T inv v)) (Phi T inv Pl.d)))) := by
  have e := theorem2_places (hyp_moveD H)
  have h2 : ssum U (fun v => isTwo v && Phi (moveD T inv Pl.d) inv v) = ssum U (fun v => isTwo v && Phi T inv v) :=
    ssum_congr (fun v _ => by
      cases h : isTwo v
      · simp
      · simp [phi_move_ne (isTwo_ne_d h)])
  have h3 : ssum U (fun v => isInf v && Phi (moveD T inv Pl.d) inv v) = ssum U (fun v => isInf v && Phi T inv v) :=
    ssum_congr (fun v _ => by
      cases h : isInf v
      · simp
      · simp [phi_move_ne (isInf_ne_d h)])
  have h4 : ssum U (fun v => isQ v && Phi (moveD T inv Pl.d) inv v) = ssum U (fun v => isQ v && Phi T inv v) :=
    ssum_congr (fun v _ => by
      cases h : isQ v
      · simp
      · simp [phi_move_ne (isQ_ne_d h)])
  rw [h2, h3, h4] at e
  revert e
  cases t <;> cases Phi T inv Pl.d <;> cases ssum U (fun v => isP v && N v) <;>
    cases ssum U (fun v => isTwo v && Phi T inv v) <;> cases ssum U (fun v => isInf v && Phi T inv v) <;>
    cases ssum U (fun v => isQ v && Phi T inv v) <;> simp

/-- at one prime `q`, `n = 1`, with the terms of Theorem 3 and `λ_q = 1`: `κ` is the five terms of Corollary 4 and `Φ_d` -/
theorem theorem6_one_q {U : List Pl} {psi0 : Pl → Bool} {T inv N : Pl → Bool} {t : Bool}
    (H : HypE U isP isB psi0 Pl.d T inv N t)
    (h2 : Pl.two ∈ U) (hinf : Pl.inf ∈ U) (hq : Pl.q 0 ∈ U)
    (honly : ∀ v ∈ U, isQ v = true → v = Pl.q 0) (hn : ∀ v ∈ U, isP v = false)
    {κ l2 ainf s1 s2 h lam : Bool} (hκ : κ = t)
    (t2 : Phi T inv Pl.two = l2) (tinf : Phi T inv Pl.inf = ainf)
    (tq : Phi T inv (Pl.q 0) = xor (xor s1 s2) (lam && h)) (hlam : lam = true) :
    κ = xor (xor l2 (xor ainf (xor s1 (xor s2 h)))) (Phi T inv Pl.d) := by
  have e := corollary4 (κ := xor t (Phi T inv Pl.d)) H.nodup (hyp_moveD H) h2 hinf hq honly hn rfl
    (l2 := l2) (ainf := ainf) (s1 := s1) (s2 := s2) (h := h) (lam := lam)
    (by rw [phi_move_ne (by decide)]; exact t2) (by rw [phi_move_ne (by decide)]; exact tinf)
    (by rw [phi_move_ne (by decide)]; exact tq) hlam
  rw [hκ]
  revert e
  cases t <;> cases Phi T inv Pl.d <;> cases l2 <;> cases ainf <;> cases s1 <;> cases s2 <;> cases h <;> simp

end Places

/-! ## Part 2: the local term at `d` -/

section Local

/-- Step (c): `U_d = {0, u}` and `Λ_d = {0, l}` are isotropic lines of a nondegenerate plane -/
structure PlaneHyp (V : Type) [AGrp V] where
  u : V
  l : V
  all : ∀ x : V, x = zero ∨ x = u ∨ x = l ∨ x = add u l
  b : V → V → Bool
  b_add_l : ∀ x y z, b (add x y) z = xor (b x z) (b y z)
  b_add_r : ∀ x y z, b x (add y z) = xor (b x y) (b x z)
  nondeg : ∀ x, x ≠ zero → ∃ y, b x y = true
  uu : b u u = false
  ll : b l l = false
  u_ne : u ≠ zero
  l_ne : l ≠ zero

namespace PlaneHyp
variable {V : Type} [AGrp V]

theorem b_zero_r (Pl : PlaneHyp V) (x : V) : Pl.b x zero = false := by
  have h := Pl.b_add_r x zero zero
  rw [zero_add] at h
  cases hz : Pl.b x zero <;> rw [hz] at h <;> simp at h

theorem b_zero_l (Pl : PlaneHyp V) (y : V) : Pl.b zero y = false := by
  have h := Pl.b_add_l zero zero y
  rw [zero_add] at h
  cases hz : Pl.b zero y <;> rw [hz] at h <;> simp at h

/-- two isotropic lines of a nondegenerate plane pair to 1 -/
theorem b_ul (Pl : PlaneHyp V) : Pl.b Pl.u Pl.l = true := by
  obtain ⟨y, hy⟩ := Pl.nondeg Pl.u Pl.u_ne
  rcases Pl.all y with rfl | rfl | rfl | rfl
  · rw [Pl.b_zero_r] at hy; exact absurd hy (by decide)
  · rw [Pl.uu] at hy; exact absurd hy (by decide)
  · exact hy
  · rw [Pl.b_add_r, Pl.uu] at hy
    simpa using hy

/-- `T_d = ⟨δ₂(H₀), ξ'_d⟩ = [H₀ ∉ 2E(ℚ_d)] · λ_d(ξ')` -/
theorem td_value [DecidableEq V] (Pl : PlaneHyp V) {x y : V} (hx : x = zero ∨ x = Pl.u) (hy : y = zero ∨ y = Pl.l) :
    Pl.b x y = (decide (x ≠ zero) && decide (y ≠ zero)) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [Pl.b_zero_r]
  · simp [Pl.b_zero_l]
  · simp [Pl.b_zero_r]
  · simp [Pl.b_ul, Pl.u_ne, Pl.l_ne]

end PlaneHyp

/-- `E(ℚ_d)/2E(ℚ_d) = {0, T₁}` with `T₁ ∉ 2E(ℚ_d)` (`c_d = 2`) -/
structure DHalf (G : Type) [AGrp G] where
  t1 : G
  t1_ne : t1 ≠ zero
  t1_dbl : add t1 t1 = zero
  all : ∀ x : G, x = zero ∨ x = t1

/-- `[x ≠ 0]` is `[H ∉ 2E(ℚ_d)]` for the class `x` of `H` -/
def nz {G : Type} [AGrp G] [DecidableEq G] (x : G) : Bool := decide (x ≠ zero)

theorem DHalf.flip {G : Type} [AGrp G] [DecidableEq G] (D : DHalf G) (x : G) : nz (add x D.t1) = !nz x := by
  rcases D.all x with rfl | rfl
  · simp [nz, zero_add, D.t1_ne]
  · simp [nz, D.t1_dbl, D.t1_ne]

/-- Step (d): `inv_d M_d = (D, α_{𝔓₁} N α_{𝔓₂})_{ℚ_d}`, which is `v_{𝔓₁}(α) + v_{𝔓₂}(α)` -/
theorem inv_value {Q K : Type} [AGrp Q] [AGrp K] (H : LHyp Q K) (a1 : Q) (a2 : K) :
    H.vQ (add a1 (H.nm a2)) = xor (H.vQ a1) (H.vK a2) := by
  rw [H.vQ_add, H.vnm]

/-- Step (e): the exchange of both primes, or the other half `H + T₁` with the prime over `w_a` exchanged, leaves
`T_d + inv_d` unchanged -/
theorem alignment {X A Q K G : Type} [AGrp X] [AGrp A] [AGrp Q] [AGrp K] [AGrp G] [DecidableEq G]
    (P : PHyp X A) (H : LHyp Q K) (D : DHalf G) (cH : G) (hflag : P.flag = (H.lam && nz cH))
    (hξ : P.vb P.c = H.vQ H.ξ1 ∧ P.va P.c = H.vK H.ξ2) {α : X} (hα : P.nF α = P.c) :
    xor (xor (P.v1' α) (P.v2' α)) (H.lam && nz cH) = P.Phi α ∧
      xor (xor (P.v1 α) (P.v2' α)) (H.lam && nz (add cH D.t1)) = P.Phi α := by
  obtain ⟨hb, ha⟩ := P.nF_v α
  rw [hα, hξ.1] at hb
  rw [hα, hξ.2] at ha
  obtain ⟨l1, l2, l3⟩ := H.lemma8_lam
  have hq : H.vQ H.ξ1 = H.lam := by
    cases hl : H.lam
    · cases h : H.vQ H.ξ1
      · rfl
      · exact absurd (l1.mpr h) (by rw [hl]; decide)
    · exact l1.mp hl
  have hk : H.vK H.ξ2 = H.lam := by rw [← l3]; exact hq
  rw [hq] at hb
  rw [hk] at ha
  unfold PHyp.Phi
  rw [hflag, D.flip]
  revert hb ha
  cases P.v1 α <;> cases P.v1' α <;> cases P.v2 α <;> cases P.v2' α <;> cases H.lam <;> cases nz cH <;> simp

/-- `T_d + inv_d = Φ_d(α)` of `InertBaseTerm.lean` -/
theorem phi_d_value {X A Q K V G : Type} [AGrp X] [AGrp A] [AGrp Q] [AGrp K] [AGrp V] [AGrp G] [DecidableEq V]
    [DecidableEq G] (P : PHyp X A) (H : LHyp Q K) (Pl : PlaneHyp V) (cH : G) (δH ξV : V)
    (hflag : P.flag = (H.lam && nz cH))
    (hδ : (δH = zero ∨ δH = Pl.u) ∧ (δH = zero ↔ cH = zero)) (hξV : (ξV = zero ∨ ξV = Pl.l) ∧ (ξV = zero ↔ H.lam = false))
    {α : X} (a1 : Q) (a2 : K) (h1 : P.v1 α = H.vQ a1) (h2 : P.v2 α = H.vK a2) :
    xor (Pl.b δH ξV) (H.vQ (add a1 (H.nm a2))) = P.Phi α := by
  rw [Pl.td_value hδ.1 hξV.1, inv_value, ← h1, ← h2]
  unfold PHyp.Phi
  rw [hflag]
  have e1 : decide (δH ≠ zero) = nz cH := by
    unfold nz
    simp only [decide_eq_decide, ne_eq]
    exact not_congr hδ.2
  have e2 : decide (ξV ≠ zero) = H.lam := by
    cases hl : H.lam
    · simp [hξV.2.mpr hl]
    · have : ξV ≠ zero := fun h => by have := hξV.2.mp h; rw [hl] at this; exact Bool.noConfusion this
      simp [this]
  rw [e1, e2]
  cases P.v1 α <;> cases P.v2 α <;> cases nz cH <;> cases H.lam <;> rfl

end Local

/-! ## Part 3: Theorem 6 -/

section Theorem6

/-- **Theorem 6.** At even `k`: `M = t + Σ_{p ∣ n} N_p` is `Φ₂ + Φ_∞ + Σ_{q ∈ T} Φ_q + Φ_d`, with `Φ_q = (s₁ + s₂) + λ_q h_q` at each `q`
(Theorem 3) and `Φ_d(α) = T_d + inv_d` the term of `InertBaseTerm.lean`: `T_d` is the pairing of the plane
(`T_d = [H ∉ 2E(ℚ_d)] λ_d`), `inv_d` the symbol at the aligned primes `𝔓₁, 𝔓₂` -/
theorem theorem6 {U : List Pl} {psi0 : Pl → Bool} {T inv N : Pl → Bool} {t : Bool}
    (H : HypE U isP isB psi0 Pl.d T inv N t) (h2 : Pl.two ∈ U) (hinf : Pl.inf ∈ U)
    {l2 ainf : Bool} (t2 : Phi T inv Pl.two = l2) (tinf : Phi T inv Pl.inf = ainf)
    {s1 s2 lam h : Pl → Bool} (hq : ∀ v ∈ U, isQ v = true → Phi T inv v = xor (xor (s1 v) (s2 v)) (lam v && h v))
    {X A Q K V G : Type} [AGrp X] [AGrp A] [AGrp Q] [AGrp K] [AGrp V] [AGrp G] [DecidableEq V] [DecidableEq G]
    (P : PHyp X A) (HL : LHyp Q K) (Pln : PlaneHyp V) (cH : G) (δH ξV : V)
    (hflag : P.flag = (HL.lam && nz cH))
    (hδ : (δH = zero ∨ δH = Pln.u) ∧ (δH = zero ↔ cH = zero))
    (hξV : (ξV = zero ∨ ξV = Pln.l) ∧ (ξV = zero ↔ HL.lam = false))
    {α : X} (a1 : Q) (a2 : K) (h1 : P.v1 α = HL.vQ a1) (h2' : P.v2 α = HL.vK a2)
    (hTd : T Pl.d = Pln.b δH ξV) (hinvd : inv Pl.d = HL.vQ (add a1 (HL.nm a2))) :
    xor t (ssum U (fun v => isP v && N v)) =
      xor l2 (xor ainf (xor (ssum U (fun v => isQ v && xor (xor (s1 v) (s2 v)) (lam v && h v))) (P.Phi α))) := by
  have e := theorem6_places H
  have hT : ssum U (fun v => isTwo v && Phi T inv v) = Phi T inv Pl.two := by
    rw [← ssum_point U H.nodup Pl.two h2 (Phi T inv)]
    exact ssum_congr (fun v _ => by rw [isTwo_eq])
  have hI : ssum U (fun v => isInf v && Phi T inv v) = Phi T inv Pl.inf := by
    rw [← ssum_point U H.nodup Pl.inf hinf (Phi T inv)]
    exact ssum_congr (fun v _ => by rw [isInf_eq])
  have hQ : ssum U (fun v => isQ v && Phi T inv v) =
      ssum U (fun v => isQ v && xor (xor (s1 v) (s2 v)) (lam v && h v)) :=
    ssum_congr (fun v hv => by
      cases hb : isQ v
      · simp
      · simp [hq v hv hb])
  have hd : Phi T inv Pl.d = P.Phi α := by
    unfold Phi
    rw [hTd, hinvd]
    exact phi_d_value P HL Pln cH δH ξV hflag hδ hξV a1 a2 h1 h2'
  rw [hT, hI, hQ, t2, tinf, hd] at e
  rw [e]
  cases ssum U (fun v => isP v && N v) <;> cases l2 <;> cases ainf <;> cases P.Phi α <;>
    cases ssum U (fun v => isQ v && xor (xor (s1 v) (s2 v)) (lam v && h v)) <;> rfl

end Theorem6

/-! ## Part 4: models and mutants -/

section Models

def UE : List Pl := [.two, .inf, .q 0, .d, .p 0, .o 0]

/-- `Φ₂ = Φ_∞ = Φ_q = Φ_d = 1` (`T`, `inv`: `(0, 1)`, `(0, 1)`, `(0, 1)`, `(1, 0)`) and `N_p = 1` -/
def TE : Pl → Bool
  | .d => true
  | _ => false

def invE : Pl → Bool
  | .two => true
  | .inf => true
  | .q _ => true
  | .p _ => true
  | _ => false

def NE : Pl → Bool
  | .p _ => true
  | _ => false

def psiE : Pl → Bool
  | .o _ => true
  | _ => false

theorem modelE_hyp : HypE UE isP isB psiE Pl.d TE invE NE (ssum UE TE) where
  nodup := by decide
  d_mem := by decide
  dB := rfl
  dP := rfl
  recip := by decide
  ps := rfl
  disj := by decide
  hpsi := by decide
  hp := by decide
  hout := by decide

theorem modelE_concl : ssum UE TE = xor (ssum UE fun v => isP v && NE v)
    (xor (ssum UE fun v => isTwo v && Phi TE invE v) (xor (ssum UE fun v => isInf v && Phi TE invE v)
      (xor (ssum UE fun v => isQ v && Phi TE invE v) (Phi TE invE Pl.d)))) := theorem6_places modelE_hyp

/-- the five terms are 1 and `t = 1` -/
theorem modelE_terms : ssum UE TE = true ∧ Phi TE invE Pl.two = true ∧ Phi TE invE Pl.inf = true ∧
    Phi TE invE (Pl.q 0) = true ∧ Phi TE invE Pl.d = true := by decide

/-- without the term at `d` the sum is wrong -/
theorem mutant_no_d : ssum UE TE ≠ xor (ssum UE fun v => isP v && NE v)
    (xor (ssum UE fun v => isTwo v && Phi TE invE v) (xor (ssum UE fun v => isInf v && Phi TE invE v)
      (ssum UE fun v => isQ v && Phi TE invE v))) := by decide

/-- forcing `T_d = inv_d` (Theorem 2 at odd `k`, `Hyp`) fails at even `k`: `T_d = 1`, `inv_d = 0` -/
theorem mutant_psi_d : TE Pl.d ≠ invE Pl.d := by decide

/-- no `Φ_p`-term `N_p`: dropping `Σ N_p` fails -/
theorem mutant_no_N : ssum UE TE ≠ xor (ssum UE fun v => isTwo v && Phi TE invE v)
    (xor (ssum UE fun v => isInf v && Phi TE invE v) (xor (ssum UE fun v => isQ v && Phi TE invE v) (Phi TE invE Pl.d))) := by
  decide

/-- reciprocity dropped: `inv_q = 0` -/
def invE' : Pl → Bool := fun v => if v = Pl.q 0 then false else invE v

theorem mutant_recip : ¬ ssum UE invE' = false := by decide

/-- the Φ_d term at `d` placed in `B` as well as `P` -/
theorem mutant_disj : ¬ (∀ v ∈ UE, isP v = true → (isB v || decide (v = Pl.p 0)) = true → False) := by decide

/-! ### The local term on `modelK`, `modelP`, a hyperbolic plane and `E(ℚ_d)/2 = ℤ/2` -/

/-- `DHalf` on `ℤ/2` -/
def dhalf2 : DHalf (Fin 2) where
  t1 := 1
  t1_ne := by decide
  t1_dbl := by decide
  all := by decide

/-- the hyperbolic plane `(ℤ/2)²` with `u = (1, 0)`, `l = (0, 1)`, `b(x, y) = x₁y₂ + x₂y₁` -/
def planeM : PlaneHyp (Fin 2 × Fin 2) where
  u := (1, 0)
  l := (0, 1)
  all := by rintro ⟨a, c⟩; revert a c; decide
  b x y := decide ((x.1 * y.2 + x.2 * y.1) = 1)
  b_add_l := by rintro ⟨a, c⟩ ⟨a', c'⟩ ⟨a'', c''⟩; revert a c a' c' a'' c''; decide
  b_add_r := by rintro ⟨a, c⟩ ⟨a', c'⟩ ⟨a'', c''⟩; revert a c a' c' a'' c''; decide
  nondeg := by
    rintro ⟨a, c⟩ h
    match a, c with
    | 0, 0 => exact absurd rfl h
    | 0, 1 => exact ⟨(1, 0), by decide⟩
    | 1, 0 => exact ⟨(0, 1), by decide⟩
    | 1, 1 => exact ⟨(1, 0), by decide⟩
  uu := by decide
  ll := by decide
  u_ne := by decide
  l_ne := by decide

/-- at `m = 1` (`d ≡ 3 mod 4`), `β = π`, `λ_d = 1`, `c = (1, 1)`, `[H ∉ 2E] = 1`: `T_d + inv_d = Φ_d(α)` for `α = (1, 0, 1, 0)` -/
theorem phi_d_model : xor (planeM.b (1, 0) (0, 1)) ((modelK 1 0 true).vQ (AGrp.add ((0, 1) : Fin 2 × Fin 2)
    ((modelK 1 0 true).nm (1, 1)))) = (modelP (1, 1) true).Phi ⟨1, 0, 1, 0⟩ := by
  have := phi_d_value (modelP (1, 1) true) (modelK 1 0 true) planeM (1 : Fin 2) (1, 0) (0, 1)
    (by decide) (by decide) (by decide) (α := ⟨1, 0, 1, 0⟩) (0, 1) (1, 1) (by decide) (by decide)
  exact this

/-- **the hypotheses of `theorem6` hold together**: `modelE`, `modelK`, `modelP`, `planeM` and `dhalf2` -/
theorem theorem6_model :
    xor (ssum UE TE) (ssum UE fun v => isP v && NE v) =
      xor true (xor true (xor (ssum UE fun v => isQ v && xor (xor true false) (false && false))
        ((modelP (1, 1) true).Phi ⟨1, 0, 1, 0⟩))) :=
  theorem6 (s1 := fun _ => true) (s2 := fun _ => false) (lam := fun _ => false) (h := fun _ => false)
    modelE_hyp (by decide) (by decide) (l2 := true) (ainf := true) (by decide) (by decide) (by decide)
    (modelP (1, 1) true) (modelK 1 0 true) planeM (1 : Fin 2) (1, 0) (0, 1) (by decide) (by decide) (by decide)
    (α := ⟨1, 0, 1, 0⟩) (0, 1) (1, 1) (by decide) (by decide) (by decide) (by decide)

/-- `alignment` at the same data: the other half `H + T₁` and the exchange of the prime over `w_a` give the same value -/
theorem alignment_model : xor (xor ((modelP (1, 1) true).v1 ⟨1, 0, 1, 0⟩) ((modelP (1, 1) true).v2' ⟨1, 0, 1, 0⟩))
    ((modelK 1 0 true).lam && nz (AGrp.add (1 : Fin 2) dhalf2.t1)) = (modelP (1, 1) true).Phi ⟨1, 0, 1, 0⟩ :=
  (alignment (modelP (1, 1) true) (modelK 1 0 true) dhalf2 (1 : Fin 2) (by decide) (by decide)
    (α := ⟨1, 0, 1, 0⟩) (by decide)).2

/-- no flip (`c_d = 1`, `T₁ ∈ 2E(ℚ_d)`, `t₁ = 0`): the other half has the same `[H ∉ 2E]`, and `Φ_d` changes by `λ_d` -/
theorem mutant_noflip : xor (xor false true) (true && decide ((0 : Fin 2) ≠ 0)) ≠ xor (xor false false) (true && decide ((0 : Fin 2) ≠ 0)) := by
  decide

/-- the lines `U_d = Λ_d` (`l = u`): `b(u, u) = 0`, so `T_d = 0` where both classes are nonzero -/
theorem mutant_same_line : planeM.b (1, 0) (1, 0) = false := by decide

end Models

end ThetaLaws.Ternary.InertBaseEven

#print axioms ThetaLaws.Ternary.InertBaseEven.phi_move_ne
#print axioms ThetaLaws.Ternary.InertBaseEven.hyp_moveD
#print axioms ThetaLaws.Ternary.InertBaseEven.isTwo_ne_d
#print axioms ThetaLaws.Ternary.InertBaseEven.isInf_ne_d
#print axioms ThetaLaws.Ternary.InertBaseEven.isQ_ne_d
#print axioms ThetaLaws.Ternary.InertBaseEven.isB_d
#print axioms ThetaLaws.Ternary.InertBaseEven.isP_d
#print axioms ThetaLaws.Ternary.InertBaseEven.theorem6_places
#print axioms ThetaLaws.Ternary.InertBaseEven.theorem6_one_q
#print axioms ThetaLaws.Ternary.InertBaseEven.PlaneHyp.b_zero_r
#print axioms ThetaLaws.Ternary.InertBaseEven.PlaneHyp.b_zero_l
#print axioms ThetaLaws.Ternary.InertBaseEven.PlaneHyp.b_ul
#print axioms ThetaLaws.Ternary.InertBaseEven.PlaneHyp.td_value
#print axioms ThetaLaws.Ternary.InertBaseEven.DHalf.flip
#print axioms ThetaLaws.Ternary.InertBaseEven.inv_value
#print axioms ThetaLaws.Ternary.InertBaseEven.alignment
#print axioms ThetaLaws.Ternary.InertBaseEven.phi_d_value
#print axioms ThetaLaws.Ternary.InertBaseEven.theorem6
#print axioms ThetaLaws.Ternary.InertBaseEven.modelE_hyp
#print axioms ThetaLaws.Ternary.InertBaseEven.modelE_concl
#print axioms ThetaLaws.Ternary.InertBaseEven.modelE_terms
#print axioms ThetaLaws.Ternary.InertBaseEven.mutant_no_d
#print axioms ThetaLaws.Ternary.InertBaseEven.mutant_psi_d
#print axioms ThetaLaws.Ternary.InertBaseEven.mutant_no_N
#print axioms ThetaLaws.Ternary.InertBaseEven.mutant_recip
#print axioms ThetaLaws.Ternary.InertBaseEven.mutant_disj
#print axioms ThetaLaws.Ternary.InertBaseEven.dhalf2
#print axioms ThetaLaws.Ternary.InertBaseEven.planeM
#print axioms ThetaLaws.Ternary.InertBaseEven.phi_d_model
#print axioms ThetaLaws.Ternary.InertBaseEven.theorem6_model
#print axioms ThetaLaws.Ternary.InertBaseEven.alignment_model
#print axioms ThetaLaws.Ternary.InertBaseEven.mutant_noflip
#print axioms ThetaLaws.Ternary.InertBaseEven.mutant_same_line
