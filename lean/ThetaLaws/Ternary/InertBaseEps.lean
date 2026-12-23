import ThetaLaws.Ternary.InertBaseG
import ThetaLaws.Ternary.InertBaseSum
import ThetaLaws.Ternary.InertBaseCochain

/-!
# Proposition 5 of `inert-base-2.md`: `ε ≡ 0` in type B2

`proofs/inert-base-2.md`, Proposition 5, with the cochains, cups and `d` of `InertBaseG.lean` for every group `G`
acting on `{0, 1, 2}`, `V = 𝔽₂³` and `e` the dot product.

**The quadratic form.** `qf v = v₀v₁ + v₀v₂ + v₁v₂` is `½ Σⱼ vⱼ` on the sum-zero vectors (`qf_half`), is `S₃`-invariant
(`qf_gact`) and has `qf (u + w) = qf u + qf w + e(u, w) + s(u) s(w)`, so polar form `e` on the sum-zero vectors
(`qf_add`). For a cocycle `ξ` with sum-zero values, `b'' = qf ∘ ξ` has `d b'' = ξ ∪ ξ` (`d_qxi`); for a sum-zero `v`,
`qf (ξ + dv) = qf ξ + β` with `β(g) = e(ξ(g), gv + v) + e(v, gv)` of the page, which is the `β` of Lemma G (`q_shift`,
`pageBeta_eq`). With `M'' = ψ ∪ b'' + c ∪ ξ` (`Mpp`), `dM'' = 0` (`dMpp`), and under the change of representatives of
Lemma G (`ξ ↦ ξ + dv`, `c ↦ c + κ`, `b'' ↦ b'' + β`), `M''` moves by `d(c ∪ v)` (`Mpp_tilde`). Where `ξ = 0` on a set
containing `h`, `M''(g, h) = 0` (`Mpp_zero`); where `ψ = 0` on `G_v`, `M'' = c ∪ ξ` there and `b''` does not enter
(`Mpp_psi_zero`, `hpsi_of_cup`). Where `ξ' = ξ`, `M = M'' + ψ ∪ b̃` with `b̃ = b + b''` (`M_split`), and
`ψ ∪ b̃` is a cocycle on a set where `b̃` is a character (`dT_cup_char`).

**The assembly.** `places_eps` works mod 2 over a finite list of places `U` as `InertBaseSum.lean`: from reciprocity for
`M''`, the alternation `⟨ξ, ξ⟩_D + ⟨ξ, ξ⟩_{D₀} = 0` (hypothesis `halt`), the PS formulas for both `D` and `D₀`, `T_v(D) +
T_v(D₀) = inv_v M''_v` where `ψ_v = 0` (at `∞`, `d` and the primes of `T`), `T_p = 0` and `inv_p M''_p = 0` at the cell
primes and 0 elsewhere, it proves `Φ''_2 = 0`. `Loc` holds the local invariants of a 2-cochain as three laws: reciprocity
for cocycles, dependence on the restriction to the decomposition groups, and additivity on cocycles there. `prop5`
joins everything: `ξ|G_p = 0` as a cochain gives `inv_p M''_p = 0` by locality, `ξ' = ξ` on `G_2` and `b̃` a character on
`G_2` give `M_2 = M''_2 + ψ ∪ b̃`, and `Φ_2(D₀, D) = T_2(D) + T_2(D₀) + inv_2 M_2 = inv_2(ψ ∪ b̃)`. With
`inv_2(ψ ∪ b̃) = ℓ` (Step 5(d) of `inert-local2.md`, a hypothesis), `Φ_2(D₀, D) = ℓ`, so `ε(D₀, D) = 0`
(`prop5_eps`). `b1_B2_noeps` joins this to `InertBaseSum.theorem1`, `theorem1_B2`: with `Φ_2(c₀, c) = ℓ₂(c₀ + c)` at
every pair of classes, `b₁ = ℓ₂(-1)` in type B2 with no `ε`.

**Models and mutants.** `modelG` is `ℤ/4 × ℤ/2` with trivial action, `ψ = n mod 2`, `ξ = ψ · (1, 1, 0)`, `c = ⌊n/2⌋ ·
(1, 1, 0)`, `b = ρ + ψ` for the second character `ρ`; every hypothesis of `prop5` holds with `Φ_2 = ℓ = 1`
(`model_prop5`), and the invariants are the commutator pairing at 2 and `q`. `Mutant_*` theorems drop one hypothesis
(on `ℤ/2 × ℤ/2`, `ℤ/2` acting by a swap, or at the places) and the conclusion fails. Not proved: the hypotheses
(reciprocity for `H²(ℚ, μ₂)`, the alternation of the pairing, the PS formula, Step 5(a), (c), (d) of `inert-local2.md`).
-/

namespace ThetaLaws.Ternary.InertBaseEps

open ThetaLaws.Ternary.InertBaseG
open ThetaLaws.Ternary.InertBaseCochain (dT Mstar dM_star)
open Grp Act

/-! ## The quadratic form -/

section QForm

/-- `½ Σⱼ vⱼ` on the sum-zero vectors: the second elementary symmetric function -/
def qf (v : V) : Bool := xor (v 0 && v 1) (xor (v 0 && v 2) (v 1 && v 2))

def ones (v : V) : Nat := (if v 0 then 1 else 0) + (if v 1 then 1 else 0) + (if v 2 then 1 else 0)

def zeroV : V := fun _ => false

theorem qf_half (v : V) (hv : s3 v = false) : qf v = decide ((ones v / 2) % 2 = 1) := by
  unfold s3 at hv
  unfold qf ones
  revert hv
  generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
  revert a b c; decide

theorem qf_add (u w : V) :
    qf (vadd u w) = xor (qf u) (xor (qf w) (xor (e u w) (s3 u && s3 w))) := by
  unfold qf vadd e s3
  dsimp only
  generalize u 0 = a0; generalize u 1 = a1; generalize u 2 = a2
  generalize w 0 = b0; generalize w 1 = b1; generalize w 2 = b2
  revert a0 a1 a2 b0 b1 b2; decide

theorem e_self (v : V) : e v v = s3 v := by
  unfold e s3
  dsimp only
  generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
  revert a b c; decide

theorem e_zero (u : V) : e u zeroV = false := by
  unfold e s3 zeroV
  simp

theorem qf_zero : qf zeroV = false := rfl

theorem qf_perm (σ : Fin 3 → Fin 3) (hσ : ∀ i j, σ i = σ j → i = j) (f : V) :
    qf (fun i => f (σ i)) = qf f := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := hσ _ _ h; revert this; decide
  have h02 : σ 0 ≠ σ 2 := fun h => by have := hσ _ _ h; revert this; decide
  have h12 : σ 1 ≠ σ 2 := fun h => by have := hσ _ _ h; revert this; decide
  unfold qf
  dsimp only
  generalize σ 0 = a at *
  generalize σ 1 = b at *
  generalize σ 2 = c at *
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl
  all_goals first
    | (exfalso; contradiction)
    | (generalize f 0 = x; generalize f 1 = y; generalize f 2 = z; revert x y z; decide)

variable {G : Type} [Grp G] [Act G]

theorem qf_gact (g : G) (v : V) : qf (gact g v) = qf v := qf_perm (act (inv g)) (act_inj _) v

theorem s3_gact (g : G) (v : V) : s3 (gact g v) = s3 v := s3_perm (act (inv g)) (act_inj _) v

theorem gact_zero (g : G) : gact g zeroV = zeroV := rfl

end QForm

/-! ## `d(q ∘ ξ) = ξ ∪ ξ` and `q(ξ + dv) = q(ξ) + β` -/

section Cochains
variable {G : Type} [Grp G] [Act G]

/-- `ξ` is a cocycle: `ξ(gh) = ξ(g) + g ξ(h)` -/
def IsCoc (ξ : G → V) : Prop := ∀ g h, ξ (mul g h) = vadd (ξ g) (gact g (ξ h))

/-- the values of `ξ` have sum zero -/
def SumZero (ξ : G → V) : Prop := ∀ g, s3 (ξ g) = false

/-- `b'' = q_ξ ∘ ξ` -/
def bpp (ξ : G → V) (g : G) : Bool := qf (ξ g)

theorem d_qxi (ξ : G → V) (hξ : IsCoc ξ) (hs : SumZero ξ) (g h : G) :
    dS (bpp ξ) g h = cup11 ξ ξ g h := by
  simp only [dS, bpp, cup11]
  rw [hξ g h, qf_add, qf_gact, hs g, Bool.false_and]
  generalize qf (ξ g) = a; generalize qf (ξ h) = b; generalize e (ξ g) (gact g (ξ h)) = c
  revert a b c; decide

/-- `β(g) = e(ξ(g), gv + v) + e(v, gv)` of the page -/
def pageBeta (ξ : G → V) (v : V) (g : G) : Bool :=
  xor (e (ξ g) (vadd (gact g v) v)) (e v (gact g v))

/-- for sum-zero `v` this is the `β` of Lemma G with `ξ' = ξ`, `v' = v` -/
theorem pageBeta_eq (ξ : G → V) (v : V) (hv : s3 v = false) (g : G) :
    pageBeta ξ v g = beta ξ ξ v v g := by
  unfold pageBeta beta cupZ cupV dV
  simp only [e_xor_right, e_self v, hv]
  rw [e_comm v (ξ g)]
  generalize e (ξ g) v = a; generalize e (ξ g) (gact g v) = b; generalize e v (gact g v) = c
  revert a b c; decide

/-- `ξ + dv` -/
def xiT (ξ : G → V) (v : V) (g : G) : V := vadd (ξ g) (dV v g)

/-- `q_ξ(ξ + dv) = q_ξ(ξ) + β` -/
theorem q_shift (ξ : G → V) (hs : SumZero ξ) (v : V) (hv : s3 v = false) (g : G) :
    bpp (xiT ξ v) g = xor (bpp ξ g) (beta ξ ξ v v g) := by
  rw [← pageBeta_eq ξ v hv g]
  unfold bpp xiT pageBeta dV
  have h1 : s3 (vadd (gact g v) v) = false := by
    rw [show vadd (gact g v) v = fun i => xor (gact g v i) (v i) from rfl, s3_xor, s3_gact, hv]; rfl
  rw [qf_add (ξ g) (vadd (gact g v) v), qf_add (gact g v) v, qf_gact, s3_gact, hv, hs g, h1,
    e_comm (gact g v) v]
  generalize qf (ξ g) = a; generalize qf v = b; generalize e v (gact g v) = c
  generalize e (ξ g) (vadd (gact g v) v) = d
  revert a b c d; decide

/-- `M'' = ψ ∪ b'' + c ∪ ξ` -/
def Mpp (ψ : G → Bool) (c ξ : G → V) : G → G → Bool := Mstar ψ (bpp ξ) c ξ

/-- `dM'' = 0` -/
theorem dMpp (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (c ξ : G → V) (hξ : IsCoc ξ)
    (hs : SumZero ξ) (hc : ∀ g h, dC c g h = cupPsi ψ ξ g h) (g h k : G) :
    dT (Mpp ψ c ξ) g h k = false :=
  dM_star ψ hψ (bpp ξ) ξ ξ c (d_qxi ξ hξ hs) hc hξ g h k

/-- `c ↦ c + κ` -/
def cT (ψ : G → Bool) (c : G → V) (v : V) (g : G) : V := vadd (c g) (kappa ψ v g)

/-- the change of representatives: `M''` moves by the coboundary `d(c ∪ v)` of Lemma G -/
theorem Mpp_tilde (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (c ξ : G → V)
    (hs : SumZero ξ) (hc : ∀ g h, dC c g h = cupPsi ψ ξ g h) (v : V) (hv : s3 v = false) (g h : G) :
    xor (Mpp ψ (cT ψ c v) (xiT ξ v) g h) (Mpp ψ c ξ g h) = dS (cupV c v) g h := by
  have key : ∀ g h, Mpp ψ (cT ψ c v) (xiT ξ v) g h = tilde ψ ξ ξ c v v (Mpp ψ c ξ) g h := by
    intro g h
    unfold Mpp Mstar cupPsiS
    rw [q_shift ξ hs v hv h]
    simp only [tilde, cupPsiS, cup11, cT, xiT, e_xor_left, e_xor_right, gact_vadd]
    generalize ψ g = p
    generalize bpp ξ h = a; generalize beta ξ ξ v v h = b
    generalize e (c g) (gact g (ξ h)) = c1; generalize e (c g) (gact g (dV v h)) = c2
    generalize e (kappa ψ v g) (gact g (ξ h)) = c3; generalize e (kappa ψ v g) (gact g (dV v h)) = c4
    revert p a b c1 c2 c3 c4; decide
  exact lemmaG' ψ hψ ξ ξ c v v (Mpp ψ c ξ) (Mpp ψ (cT ψ c v) (xiT ξ v)) hc key g h

end Cochains

/-! ## Local facts about `M''` and `M` -/

section Local
variable {G : Type} [Grp G] [Act G]

/-- `ξ(h) = 0` gives `M''(g, h) = 0` -/
theorem Mpp_zero (ψ : G → Bool) (c ξ : G → V) (g h : G) (hh : ξ h = zeroV) : Mpp ψ c ξ g h = false := by
  unfold Mpp Mstar cupPsiS cup11 bpp
  rw [hh, qf_zero, gact_zero, e_zero]
  generalize ψ g = p
  revert p; decide

/-- where `ψ(g) = 0`, `M''(g, h) = (c ∪ ξ)(g, h)`: `b''` does not enter -/
theorem Mpp_psi_zero (ψ : G → Bool) (c ξ : G → V) (g h : G) (hg : ψ g = false) :
    Mpp ψ c ξ g h = cup11 c ξ g h := by
  unfold Mpp Mstar cupPsiS
  rw [hg, Bool.false_and, Bool.false_xor]

/-- where `ξ' = ξ`: `M = M'' + ψ ∪ b̃` with `b̃ = b + b''` -/
theorem M_split (ψ : G → Bool) (b : G → Bool) (c ξ ξ' : G → V) (g h : G) (hh : ξ' h = ξ h) :
    Mstar ψ b c ξ' g h = xor (Mpp ψ c ξ g h) (cupPsiS ψ (fun z => xor (b z) (bpp ξ z)) g h) := by
  simp only [Mpp, Mstar, cupPsiS, cup11]
  rw [hh]
  generalize ψ g = p; generalize b h = a; generalize bpp ξ h = a'
  generalize e (c g) (gact g (ξ h)) = x
  revert p a a' x; decide

omit [Act G] in
/-- `ψ ∪ b̃` is a cocycle where `b̃` is a character -/
theorem dT_cup_char (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (bt : G → Bool)
    (H : G → Bool) (hchar : ∀ h k, H h = true → H k = true → bt (mul h k) = xor (bt h) (bt k))
    (g h k : G) (hh : H h = true) (hk : H k = true) : dT (cupPsiS ψ bt) g h k = false := by
  unfold dT cupPsiS
  rw [hψ g h, hchar h k hh hk]
  generalize ψ g = p; generalize ψ h = q; generalize bt h = a; generalize bt k = b
  revert p q a b; decide

/-- `dT M = 0` on `H` -/
def CocOn (H : G → Bool) (M : G → G → Bool) : Prop :=
  ∀ g h k, H g = true → H h = true → H k = true → dT M g h k = false

end Local

/-! ## The places -/

section Places
open ThetaLaws.Ternary.InertBaseSum (Pl ssum ssum_congr ssum_xor ssum_false ssum_point isP isB isTwo isInf isQ
  isTwo_eq Phi theorem2_places)

/-- the places where `ψ = ψ_{D/D₀}` is trivial: `∞`, `d` and the primes of `T` -/
def isZ : Pl → Bool
  | .inf => true
  | .q _ => true
  | .d => true
  | _ => false

theorem isZ_of_isInf {v : Pl} (h : isInf v = true) : isZ v = true := by cases v <;> simp_all [isInf, isZ]

theorem isZ_of_isQ {v : Pl} (h : isQ v = true) : isZ v = true := by cases v <;> simp_all [isQ, isZ]

/-- `Φ''_2(D₀, D) = T_2(D) + T_2(D₀) + inv_2 M''_2 = 0`, from reciprocity for `M''`, the alternation of the pairing,
the PS formulas for `D` and `D₀`, and the local values at `∞`, `q`, `d`, the cell primes and the other places -/
theorem places_eps {U : List Pl} (hU : U.Nodup) (h2 : Pl.two ∈ U) {TD TD0 inv : Pl → Bool} {pD pD0 : Bool}
    (hPS : pD = ssum U TD) (hPS0 : pD0 = ssum U TD0) (halt : xor pD pD0 = false)
    (recip : ssum U inv = false)
    (hpsi : ∀ v ∈ U, isZ v = true → xor (TD v) (TD0 v) = inv v)
    (hcellT : ∀ v ∈ U, isP v = true → xor (TD v) (TD0 v) = false)
    (hcellI : ∀ v ∈ U, isP v = true → inv v = false)
    (hoth : ∀ v ∈ U, isB v = false → isP v = false → v ≠ Pl.d →
      xor (TD v) (TD0 v) = false ∧ inv v = false) :
    xor (xor (TD Pl.two) (TD0 Pl.two)) (inv Pl.two) = false := by
  have H : ThetaLaws.Ternary.InertBaseSum.Hyp U isP isB isZ Pl.d (fun v => xor (TD v) (TD0 v)) inv inv
      (xor pD pD0) :=
    { recip := recip
      ps := by rw [hPS, hPS0, ← ssum_xor]
      disj := by
        intro v _ h1 h2'
        cases v <;> simp_all [isP, isB]
      psi_d := rfl
      hpsi := fun v hv hz => hpsi v hv hz
      hp := fun v hv hp => ⟨hcellT v hv hp, rfl⟩
      hout := hoth }
  have e := theorem2_places H
  have hN : ssum U (fun v => isP v && inv v) = false := by
    rw [← ssum_false U]
    exact ssum_congr (fun v hv => by cases hp : isP v <;> simp [hcellI v hv, hp])
  have hI : ssum U (fun v => isInf v && Phi (fun v => xor (TD v) (TD0 v)) inv v) = false := by
    rw [← ssum_false U]
    refine ssum_congr (fun v hv => ?_)
    cases hi : isInf v
    · simp
    · have := hpsi v hv (isZ_of_isInf hi)
      simp [Phi, this]
  have hQ : ssum U (fun v => isQ v && Phi (fun v => xor (TD v) (TD0 v)) inv v) = false := by
    rw [← ssum_false U]
    refine ssum_congr (fun v hv => ?_)
    cases hi : isQ v
    · simp
    · have := hpsi v hv (isZ_of_isQ hi)
      simp [Phi, this]
  have hT : ssum U (fun v => isTwo v && Phi (fun v => xor (TD v) (TD0 v)) inv v) =
      Phi (fun v => xor (TD v) (TD0 v)) inv Pl.two := by
    rw [← ssum_point U hU Pl.two h2 (Phi (fun v => xor (TD v) (TD0 v)) inv)]
    exact ssum_congr (fun v _ => by rw [isTwo_eq])
  rw [halt, hN, hI, hQ, hT] at e
  revert e
  simp only [Phi]
  cases xor (TD Pl.two) (TD0 Pl.two) <;> cases inv Pl.two <;> decide

/-! ## Local invariants of a 2-cochain -/

/-- the local invariants `inv M v` of a 2-cochain `M` at the places `U`, with the three laws used: reciprocity for
2-cocycles, dependence on the restriction to the decomposition groups `dec v`, and additivity on cocycles there -/
structure Loc (G : Type) [Grp G] (U : List Pl) where
  inv : (G → G → Bool) → Pl → Bool
  dec : Pl → G → Bool
  recip : ∀ M, (∀ g h k, dT M g h k = false) → ssum U (inv M) = false
  loc : ∀ M M' v, (∀ g h, dec v g = true → dec v h = true → M g h = M' g h) → inv M v = inv M' v
  add : ∀ M M' v, CocOn (dec v) M → CocOn (dec v) M' →
    inv (fun g h => xor (M g h) (M' g h)) v = xor (inv M v) (inv M' v)

theorem Loc.inv_zero {G : Type} [Grp G] {U : List Pl} (L : Loc G U) (v : Pl) :
    L.inv (fun _ _ => false) v = false := by
  have h := L.add (fun _ _ => false) (fun _ _ => false) v (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  change L.inv (fun _ _ => false) v = xor (L.inv (fun _ _ => false) v) (L.inv (fun _ _ => false) v) at h
  generalize L.inv (fun _ _ => false) v = x at h ⊢
  revert x; decide

/-- `T_v(D) + T_v(D₀) = inv_v(c ∪ ξ)` where `ψ = 0` on `G_v` is the same as the same equation for `M''`: `b''` does not
enter -/
theorem hpsi_of_cup {G : Type} [Grp G] [Act G] {U : List Pl} (L : Loc G U) (ψ : G → Bool) (c ξ : G → V)
    (v : Pl) (hψ0 : ∀ g, L.dec v g = true → ψ g = false) {t : Bool}
    (ht : t = L.inv (fun g h => cup11 c ξ g h) v) : t = L.inv (Mpp ψ c ξ) v := by
  rw [ht]
  exact L.loc _ _ v (fun g h hg _ => (Mpp_psi_zero ψ c ξ g h (hψ0 g hg)).symm)

end Places

/-! ## Proposition 5 -/

section Prop5
open ThetaLaws.Ternary.InertBaseSum (Pl ssum isP isB isTwo)
variable {G : Type} [Grp G] [Act G] {U : List Pl}

/-- Proposition 5: `Φ_2(D₀, D) = T_2(D) + T_2(D₀) + inv_2 M_2 = inv_2(ψ ∪ b̃)` for `b̃ = b + q_ξ ∘ ξ`, the entry
`M = ψ ∪ b + c ∪ ξ'` with `ξ' = ξ` on `G_2` and `b̃` a character there. `TD`, `TD0` are the local terms `T_v(D)`,
`T_v(D₀)`, `pD`, `pD0` the pairings `⟨ξ, ξ⟩_D`, `⟨ξ, ξ⟩_{D₀}` -/
theorem prop5_inv (L : Loc G U) (hU : U.Nodup) (h2 : Pl.two ∈ U)
    (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (b : G → Bool) (c ξ ξ' : G → V)
    (hξ : IsCoc ξ) (hs : SumZero ξ) (hc : ∀ g h, dC c g h = cupPsi ψ ξ g h)
    (hcell : ∀ v ∈ U, isP v = true → ∀ h, L.dec v h = true → ξ h = zeroV)
    (hξ2 : ∀ h, L.dec Pl.two h = true → ξ' h = ξ h)
    (hchar : ∀ g h, L.dec Pl.two g = true → L.dec Pl.two h = true →
      xor (b (mul g h)) (bpp ξ (mul g h)) = xor (xor (b g) (bpp ξ g)) (xor (b h) (bpp ξ h)))
    {TD TD0 : Pl → Bool} {pD pD0 : Bool}
    (hPS : pD = ssum U TD) (hPS0 : pD0 = ssum U TD0) (halt : xor pD pD0 = false)
    (hpsi : ∀ v ∈ U, isZ v = true → xor (TD v) (TD0 v) = L.inv (Mpp ψ c ξ) v)
    (hcellT : ∀ v ∈ U, isP v = true → xor (TD v) (TD0 v) = false)
    (hoth : ∀ v ∈ U, isB v = false → isP v = false → v ≠ Pl.d →
      xor (TD v) (TD0 v) = false ∧ L.inv (Mpp ψ c ξ) v = false) :
    xor (xor (TD Pl.two) (TD0 Pl.two)) (L.inv (Mstar ψ b c ξ') Pl.two) =
      L.inv (cupPsiS ψ (fun z => xor (b z) (bpp ξ z))) Pl.two := by
  have hcoc : ∀ g h k, dT (Mpp ψ c ξ) g h k = false := dMpp ψ hψ c ξ hξ hs hc
  have hcellI : ∀ v ∈ U, isP v = true → L.inv (Mpp ψ c ξ) v = false := by
    intro v hv hp
    have := L.loc (Mpp ψ c ξ) (fun _ _ => false) v
      (fun g h _ hh => Mpp_zero ψ c ξ g h (hcell v hv hp h hh))
    rw [this]; exact L.inv_zero v
  have h0 := places_eps hU h2 hPS hPS0 halt (L.recip _ hcoc) hpsi hcellT hcellI hoth
  have hsplit : L.inv (Mstar ψ b c ξ') Pl.two =
      xor (L.inv (Mpp ψ c ξ) Pl.two) (L.inv (cupPsiS ψ (fun z => xor (b z) (bpp ξ z))) Pl.two) := by
    rw [L.loc (Mstar ψ b c ξ')
      (fun g h => xor (Mpp ψ c ξ g h) (cupPsiS ψ (fun z => xor (b z) (bpp ξ z)) g h)) Pl.two
      (fun g h _ hh => M_split ψ b c ξ ξ' g h (hξ2 h hh))]
    exact L.add _ _ Pl.two (fun g h k _ _ _ => hcoc g h k)
      (fun g h k _ hh hk => dT_cup_char ψ hψ (fun z => xor (b z) (bpp ξ z)) (L.dec Pl.two)
        (fun x y hx hy => hchar x y hx hy) g h k hh hk)
  rw [hsplit]
  revert h0
  generalize xor (TD Pl.two) (TD0 Pl.two) = t
  generalize L.inv (Mpp ψ c ξ) Pl.two = i
  generalize L.inv (cupPsiS ψ (fun z => xor (b z) (bpp ξ z))) Pl.two = x
  revert t i x; decide

/-- Proposition 5: with `inv_2(ψ ∪ b̃) = ℓ` (Step 5(d) of `inert-local2.md`), `Φ_2(D₀, D) = ℓ`, so
`ε(D₀, D) = Φ_2(D₀, D) + ℓ = 0` -/
theorem prop5 (L : Loc G U) (hU : U.Nodup) (h2 : Pl.two ∈ U)
    (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (b : G → Bool) (c ξ ξ' : G → V)
    (hξ : IsCoc ξ) (hs : SumZero ξ) (hc : ∀ g h, dC c g h = cupPsi ψ ξ g h)
    (hcell : ∀ v ∈ U, isP v = true → ∀ h, L.dec v h = true → ξ h = zeroV)
    (hξ2 : ∀ h, L.dec Pl.two h = true → ξ' h = ξ h)
    (hchar : ∀ g h, L.dec Pl.two g = true → L.dec Pl.two h = true →
      xor (b (mul g h)) (bpp ξ (mul g h)) = xor (xor (b g) (bpp ξ g)) (xor (b h) (bpp ξ h)))
    {TD TD0 : Pl → Bool} {pD pD0 : Bool}
    (hPS : pD = ssum U TD) (hPS0 : pD0 = ssum U TD0) (halt : xor pD pD0 = false)
    (hpsi : ∀ v ∈ U, isZ v = true → xor (TD v) (TD0 v) = L.inv (Mpp ψ c ξ) v)
    (hcellT : ∀ v ∈ U, isP v = true → xor (TD v) (TD0 v) = false)
    (hoth : ∀ v ∈ U, isB v = false → isP v = false → v ≠ Pl.d →
      xor (TD v) (TD0 v) = false ∧ L.inv (Mpp ψ c ξ) v = false)
    (ell : Bool) (h5d : L.inv (cupPsiS ψ (fun z => xor (b z) (bpp ξ z))) Pl.two = ell) :
    xor (xor (xor (TD Pl.two) (TD0 Pl.two)) (L.inv (Mstar ψ b c ξ') Pl.two)) ell = false := by
  rw [prop5_inv L hU h2 ψ hψ b c ξ ξ' hξ hs hc hcell hξ2 hchar hPS hPS0 halt hpsi hcellT hoth, h5d]
  exact Bool.xor_self _

end Prop5

/-! ## Joined to Theorem 1 -/

section Join
open ThetaLaws.Ternary.InertBaseSum (Cls2 cadd negone theorem1 theorem1_B2)

theorem cadd_zero_left (c : Cls2) : cadd (false, false) c = c := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> rfl

/-- `b₁ = ℓ₂(-1)` in type B2 with no `ε`: `p5` is Proposition 5 at every pair of classes of `D₀, D`
(`Φ₂(D₀, D) = ℓ₂(D/D₀)`), `cocycle` and `hl` are as in `theorem1_B2` -/
theorem b1_B2_noeps {Q : Type} (M : Cls2 → Q → Bool) (A b1 b2 : Bool) (Lq : Q → Bool)
    (affine : ∀ x1 x2 y, M (x1, x2) y = xor (xor A (xor (b1 && x1) (b2 && x2))) (Lq y))
    (Phi2 : Cls2 → Cls2 → Bool) (Phiq : Q → Q → Bool) (hq : ∀ y, Phiq y y = false)
    (step1 : ∀ c c' y y', xor (M c y) (M c' y') = xor (Phi2 c c') (Phiq y y'))
    (cocycle : ∀ c0 c1 c2, Phi2 c0 c2 = xor (Phi2 c0 c1) (Phi2 c1 c2))
    (l : Cls2 → Bool) (hl : ∀ a b, l (cadd a b) = xor (l a) (l b))
    (p5 : ∀ c0 c, Phi2 c0 c = l (cadd c0 c)) (c : Cls2) (y : Q) : b1 = l (true, false) := by
  have h1 := theorem1 M A b1 b2 Lq affine Phi2 Phiq hq step1 c y
  have h2 := theorem1_B2 Phi2 l (fun _ => false) cocycle hl (fun _ _ => rfl)
    (fun c => by rw [p5, cadd_zero_left]; exact (Bool.xor_false _).symm) c
  rw [h1, h2]
  exact Bool.xor_false _

/-- the same with `ε` read off: `Φ₂(1, c) = ℓ₂(c)` for every class, so `ε = 0` -/
theorem eps_zero (Phi2 : Cls2 → Cls2 → Bool) (l : Cls2 → Bool) (p5 : ∀ c0 c, Phi2 c0 c = l (cadd c0 c))
    (c : Cls2) : xor (Phi2 (false, false) c) (l c) = false := by
  rw [p5, cadd_zero_left]; exact Bool.xor_self _

/-- the hypotheses hold together: `M = x₁` of `InertBaseSum.lean`, `ℓ₂(c) = x₁`, `b₁ = 1 = ℓ₂(-1)` -/
theorem model_b1_noeps : true = (fun c : Cls2 => c.1) (true, false) :=
  b1_B2_noeps ThetaLaws.Ternary.InertBaseSum.M1 false true false (fun _ => false)
    (fun x1 x2 y => by cases x1 <;> cases x2 <;> rfl) ThetaLaws.Ternary.InertBaseSum.Phi2a
    (fun _ _ => false) (fun _ => rfl)
    (fun c c' y y' => by simp [ThetaLaws.Ternary.InertBaseSum.M1, ThetaLaws.Ternary.InertBaseSum.Phi2a])
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩ ⟨f, g⟩
      revert a b c d f g; decide)
    (fun c : Cls2 => c.1)
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩
      revert a b c d; decide)
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩
      revert a b c d; decide)
    (false, false) ()

/-- with `ℓ₂(c) = x₂` Proposition 5 fails for this `Φ₂`, and `b₁ = 1 ≠ ℓ₂(-1) = 0` -/
theorem mutant_l : ¬ (∀ c0 c : Cls2, ThetaLaws.Ternary.InertBaseSum.Phi2a c0 c = (fun c : Cls2 => c.2) (cadd c0 c)) ∧
    true ≠ (fun c : Cls2 => c.2) (true, false) := by
  refine ⟨fun h => ?_, by decide⟩
  have := h (true, false) (false, false)
  revert this; decide

end Join

/-! ## A model: `ℤ/4 × ℤ/2` with trivial action -/

section Model
open ThetaLaws.Ternary.InertBaseSum (Pl ssum U0 isP isB isTwo)

abbrev GM := Fin 4 × Fin 2

instance instGrpGM : Grp GM where
  one := (0, 0)
  mul a b := (a.1 + b.1, a.2 + b.2)
  inv a := (0 - a.1, 0 - a.2)
  mul_assoc := by
    rintro ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩
    revert a u b v c w; decide
  one_mul := by
    rintro ⟨a, u⟩
    revert a u; decide
  inv_mul := by
    rintro ⟨a, u⟩
    revert a u; decide

instance instActGM : Act GM where
  act _ i := i
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

def g1 : GM := (1, 0)
def g2 : GM := (0, 1)
def p2 : GM := (2, 0)

/-- `ψ = n mod 2` on `ℤ/4` -/
def ψM : GM → Bool := fun g => decide (g.1.val % 2 = 1)
/-- the character of `ℤ/2` -/
def ρM : GM → Bool := fun g => decide (g.2.val = 1)
/-- `(1, 1, 0)`, of sum zero -/
def v0M : V := fun i => decide (i.val < 2)
def ξM : GM → V := fun g => sc (ψM g) v0M
def cM : GM → V := fun g => sc (decide (g.1.val / 2 = 1)) v0M
def bM : GM → Bool := fun g => xor (ρM g) (ψM g)

theorem ψM_hom : ∀ g h : GM, ψM (mul g h) = xor (ψM g) (ψM h) := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  revert a u b v; decide

theorem ξM_coc : IsCoc ξM := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  funext j
  revert a u b v j; decide

theorem ξM_sum : SumZero ξM := by
  rintro ⟨a, u⟩
  revert a u; decide

theorem cM_dc : ∀ g h : GM, dC cM g h = cupPsi ψM ξM g h := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  funext j
  revert a u b v j; decide

/-- `db = ξ ∪ ξ'` with `ξ' = ξ` -/
theorem bM_db : ∀ g h : GM, dS bM g h = cup11 ξM ξM g h := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  revert a u b v; decide

/-- `b̃ = b + q_ξ ∘ ξ` is the character `ρ` -/
theorem bM_tilde : ∀ g : GM, xor (bM g) (bpp ξM g) = ρM g := by
  rintro ⟨a, u⟩
  revert a u; decide

def commA (M : GM → GM → Bool) : Bool := xor (M g1 g2) (M g2 g1)
def commP (M : GM → GM → Bool) : Bool := xor (M p2 g2) (M g2 p2)

def invM (M : GM → GM → Bool) : Pl → Bool
  | .two => commA M
  | .q _ => commA M
  | .p _ => commP M
  | .o _ => commP M
  | .inf => false
  | .d => false

def decM : Pl → GM → Bool
  | .p _ => fun g => !ψM g
  | .o _ => fun g => !ψM g
  | _ => fun _ => true

/-- the local invariants: the commutator pairing, at `2` and `q`; at the cell prime and the other place the commutator
of the elements of `ker ψ` -/
def LM : Loc GM U0 where
  inv := invM
  dec := decM
  recip := by
    intro M _
    cases h1 : commA M <;> cases h2 : commP M <;> simp [ssum, U0, invM, h1, h2]
  loc := by
    intro M M' v h
    cases v
    · simp only [invM, commA]; rw [h g1 g2 rfl rfl, h g2 g1 rfl rfl]
    · rfl
    · simp only [invM, commA]; rw [h g1 g2 rfl rfl, h g2 g1 rfl rfl]
    · rfl
    · simp only [invM, commP]; rw [h p2 g2 (by simp only [decM]; decide) (by simp only [decM]; decide), h g2 p2 (by simp only [decM]; decide) (by simp only [decM]; decide)]
    · simp only [invM, commP]; rw [h p2 g2 (by simp only [decM]; decide) (by simp only [decM]; decide), h g2 p2 (by simp only [decM]; decide) (by simp only [decM]; decide)]
  add := by
    intro M M' v _ _
    cases v <;> simp only [invM, commA, commP] <;>
      first
      | rfl
      | (generalize M g1 g2 = a1; generalize M' g1 g2 = a2; generalize M g2 g1 = a3
         generalize M' g2 g1 = a4; revert a1 a2 a3 a4; decide)
      | (generalize M p2 g2 = a1; generalize M' p2 g2 = a2; generalize M g2 p2 = a3
         generalize M' g2 p2 = a4; revert a1 a2 a3 a4; decide)

/-- `T_2(D) = T_2(D₀) = 1` and `T_d = 1` for both -/
def TM : Pl → Bool := fun v => isTwo v || decide (v = Pl.d)

theorem model_prop5 :
    xor (xor (TM Pl.two) (TM Pl.two)) (LM.inv (Mstar ψM bM cM ξM) Pl.two) =
      LM.inv (cupPsiS ψM (fun z => xor (bM z) (bpp ξM z))) Pl.two :=
  prop5_inv LM (by decide) (by decide) ψM ψM_hom bM cM ξM ξM ξM_coc ξM_sum cM_dc
    (fun v _ hp h hh => by
      cases v with
      | p i =>
        have hh' : decM (Pl.p i) h = true := hh
        have h0 : ψM h = false := by simpa [decM] using hh'
        show sc (ψM h) v0M = zeroV
        rw [h0]; rfl
      | _ => simp [isP] at hp)
    (fun _ _ => rfl)
    (fun g h _ _ => by
      rw [bM_tilde, bM_tilde, bM_tilde]
      rcases g with ⟨a, u⟩; rcases h with ⟨b, v⟩
      revert a u b v; decide)
    (pD := ssum U0 TM) (pD0 := ssum U0 TM) rfl rfl (Bool.xor_self _)
    (by decide) (by decide) (by decide)

/-- `M''` is not zero, and the entry has `Φ_2 = ℓ = 1`: `ε = 0` with `Φ_2 ≠ 0` -/
theorem model_Mpp_nonzero : Mpp ψM cM ξM g1 g1 = true := by decide

theorem model_value : LM.inv (cupPsiS ψM (fun z => xor (bM z) (bpp ξM z))) Pl.two = true := by decide

/-- `ε = 0`: `Φ_2 + ℓ = 0` with `ℓ = 1`, from `prop5` -/
theorem model_eps : xor (xor (xor (TM Pl.two) (TM Pl.two)) (LM.inv (Mstar ψM bM cM ξM) Pl.two)) true = false :=
  prop5 LM (by decide) (by decide) ψM ψM_hom bM cM ξM ξM ξM_coc ξM_sum cM_dc
    (fun v _ hp h hh => by
      cases v with
      | p i =>
        have hh' : decM (Pl.p i) h = true := hh
        have h0 : ψM h = false := by simpa [decM] using hh'
        show sc (ψM h) v0M = zeroV
        rw [h0]; rfl
      | _ => simp [isP] at hp)
    (fun _ _ => rfl)
    (fun g h _ _ => by
      rw [bM_tilde, bM_tilde, bM_tilde]
      rcases g with ⟨a, u⟩; rcases h with ⟨b, v⟩
      revert a u b v; decide)
    (pD := ssum U0 TM) (pD0 := ssum U0 TM) rfl rfl (Bool.xor_self _)
    (by decide) (by decide) (by decide) true model_value

theorem model_Phi2 :
    xor (xor (TM Pl.two) (TM Pl.two)) (LM.inv (Mstar ψM bM cM ξM) Pl.two) = true := by
  rw [model_prop5]; exact model_value

/-- the entry has `ξ' = ξ` here, so `M = M'' + ψ ∪ b̃` at every pair -/
theorem model_split : ∀ g h : GM, Mstar ψM bM cM ξM g h =
    xor (Mpp ψM cM ξM g h) (cupPsiS ψM (fun z => xor (bM z) (bpp ξM z)) g h) := by
  intro g h
  exact M_split ψM bM cM ξM ξM g h rfl

/-- the change of representatives of Lemma G on the model, `v = (1, 1, 0)` -/
theorem model_tilde : ∀ g h : GM, xor (Mpp ψM (cT ψM cM v0M) (xiT ξM v0M) g h) (Mpp ψM cM ξM g h) =
    dS (cupV cM v0M) g h := by
  intro g h
  exact Mpp_tilde ψM ψM_hom cM ξM ξM_sum cM_dc v0M (by decide) g h

end Model

/-! ## Mutants at the places -/

section PlacesMutants
open ThetaLaws.Ternary.InertBaseSum (Pl ssum U0 isP isB isTwo)

structure PD where
  TD : Pl → Bool
  TD0 : Pl → Bool
  inv : Pl → Bool
  pD : Bool
  pD0 : Bool

namespace PD
abbrev ps (D : PD) : Prop := D.pD = ssum U0 D.TD
abbrev ps0 (D : PD) : Prop := D.pD0 = ssum U0 D.TD0
abbrev alt (D : PD) : Prop := xor D.pD D.pD0 = false
abbrev recip (D : PD) : Prop := ssum U0 D.inv = false
abbrev hpsi (D : PD) : Prop := ∀ v ∈ U0, isZ v = true → xor (D.TD v) (D.TD0 v) = D.inv v
abbrev hcT (D : PD) : Prop := ∀ v ∈ U0, isP v = true → xor (D.TD v) (D.TD0 v) = false
abbrev hcI (D : PD) : Prop := ∀ v ∈ U0, isP v = true → D.inv v = false
abbrev hoth (D : PD) : Prop := ∀ v ∈ U0, isB v = false → isP v = false → v ≠ Pl.d →
  xor (D.TD v) (D.TD0 v) = false ∧ D.inv v = false
abbrev concl (D : PD) : Prop := xor (xor (D.TD Pl.two) (D.TD0 Pl.two)) (D.inv Pl.two) = false

theorem thm (D : PD) (h1 : D.ps) (h2 : D.ps0) (h3 : D.alt) (h4 : D.recip) (h5 : D.hpsi) (h6 : D.hcT)
    (h7 : D.hcI) (h8 : D.hoth) : D.concl :=
  places_eps (by decide) (by decide) h1 h2 h3 h4 h5 h6 h7 h8
end PD

/-- `T_2 = T_d = 1` for `D` and `D₀`; every hypothesis holds -/
def basePD : PD := ⟨TM, TM, fun _ => false, ssum U0 TM, ssum U0 TM⟩

theorem base_ok : basePD.ps ∧ basePD.ps0 ∧ basePD.alt ∧ basePD.recip ∧ basePD.hpsi ∧ basePD.hcT ∧
    basePD.hcI ∧ basePD.hoth ∧ basePD.concl := by decide

/-- no alternation: `T_2(D₀) = 0` and the pairings differ -/
def noAlt : PD := ⟨TM, fun v => decide (v = Pl.d), fun _ => false, ssum U0 TM, ssum U0 (fun v => decide (v = Pl.d))⟩

theorem mutant_alt : noAlt.ps ∧ noAlt.ps0 ∧ ¬ noAlt.alt ∧ noAlt.recip ∧ noAlt.hpsi ∧ noAlt.hcT ∧ noAlt.hcI ∧
    noAlt.hoth ∧ ¬ noAlt.concl := by decide

/-- no reciprocity for `M''`: `inv_2 = 1` alone -/
def noRecipPD : PD := { basePD with inv := fun v => isTwo v }

theorem mutant_recip : noRecipPD.ps ∧ noRecipPD.ps0 ∧ noRecipPD.alt ∧ ¬ noRecipPD.recip ∧ noRecipPD.hpsi ∧
    noRecipPD.hcT ∧ noRecipPD.hcI ∧ noRecipPD.hoth ∧ ¬ noRecipPD.concl := by decide

/-- `Φ''_q ≠ 0`: `T_q(D) = 1`, compensated at 2 so that the pairings agree -/
def noPsiPD : PD := ⟨fun v => isTwo v || decide (v = Pl.q 0), fun _ => false, fun _ => false, false, false⟩

theorem mutant_psi : noPsiPD.ps ∧ noPsiPD.ps0 ∧ noPsiPD.alt ∧ noPsiPD.recip ∧ ¬ noPsiPD.hpsi ∧ noPsiPD.hcT ∧
    noPsiPD.hcI ∧ noPsiPD.hoth ∧ ¬ noPsiPD.concl := by decide

/-- `T_p ≠ 0` at the cell prime -/
def noCellT : PD := ⟨fun v => isTwo v || decide (v = Pl.p 0), fun _ => false, fun _ => false, false, false⟩

theorem mutant_cellT : noCellT.ps ∧ noCellT.ps0 ∧ noCellT.alt ∧ noCellT.recip ∧ noCellT.hpsi ∧ ¬ noCellT.hcT ∧
    noCellT.hcI ∧ noCellT.hoth ∧ ¬ noCellT.concl := by decide

/-- `inv_p M''_p ≠ 0` at the cell prime, with reciprocity kept by `inv_2 = 1` -/
def noCellI : PD := { basePD with inv := fun v => isTwo v || decide (v = Pl.p 0) }

theorem mutant_cellI : noCellI.ps ∧ noCellI.ps0 ∧ noCellI.alt ∧ noCellI.recip ∧ noCellI.hpsi ∧ noCellI.hcT ∧
    ¬ noCellI.hcI ∧ noCellI.hoth ∧ ¬ noCellI.concl := by decide

/-- a term at a place outside `S'` -/
def noOth : PD := ⟨fun v => isTwo v || decide (v = Pl.o 0), fun _ => false, fun _ => false, false, false⟩

theorem mutant_oth : noOth.ps ∧ noOth.ps0 ∧ noOth.alt ∧ noOth.recip ∧ noOth.hpsi ∧ noOth.hcT ∧ noOth.hcI ∧
    ¬ noOth.hoth ∧ ¬ noOth.concl := by decide

/-- no PS formula for `D` -/
def noPSPD : PD := ⟨fun v => isTwo v, fun _ => false, fun _ => false, false, false⟩

theorem mutant_ps : ¬ noPSPD.ps ∧ noPSPD.ps0 ∧ noPSPD.alt ∧ noPSPD.recip ∧ noPSPD.hpsi ∧ noPSPD.hcT ∧
    noPSPD.hcI ∧ noPSPD.hoth ∧ ¬ noPSPD.concl := by decide

end PlacesMutants

/-! ## Mutants of the cochain identities -/

section CochainMutants

instance instGrpBB : Grp (Bool × Bool) where
  one := (false, false)
  mul a b := (xor a.1 b.1, xor a.2 b.2)
  inv a := a
  mul_assoc := by
    rintro ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩
    revert a u b v c w; decide
  one_mul := by
    rintro ⟨a, u⟩
    revert a u; decide
  inv_mul := by
    rintro ⟨a, u⟩
    revert a u; decide

instance instActBB : Act (Bool × Bool) where
  act _ i := i
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

/-- `(1, 1, 0)` and `(0, 1, 1)`, with `e = 1` -/
def v0B : V := fun i => decide (i.val < 2)
def w0B : V := fun i => decide (0 < i.val)
def ξB : Bool × Bool → V := fun g => vadd (sc g.1 v0B) (sc g.2 w0B)

theorem ξB_coc : IsCoc ξB := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  funext j
  revert a u b v j; decide

theorem ξB_sum : SumZero ξB := by
  rintro ⟨a, u⟩
  revert a u; decide

/-- `d(q ∘ ξ) = ξ ∪ ξ` with `ξ ∪ ξ ≠ 0` -/
theorem d_qxi_model : ∀ g h : Bool × Bool, dS (bpp ξB) g h = cup11 ξB ξB g h := d_qxi ξB ξB_coc ξB_sum

theorem cup_ne_zero : cup11 ξB ξB (true, false) (false, true) = true := by decide

/-- `q = 0` -/
theorem mutant_q_zero : dS (fun _ => false) (true, false) (false, true) ≠
    cup11 ξB ξB (true, false) (false, true) := by decide

/-- `q` linear (polar form 0) -/
theorem mutant_q_linear : dS (fun z => ξB z 0) (true, false) (false, true) ≠
    cup11 ξB ξB (true, false) (false, true) := by decide

/-- `ℤ/2` swapping `0, 1`, `ξ = dw` with `w = (1, 0, 1)`, `v = w` -/
def wS : V := vec true false true
def ξS : Bool → V := dV wS

theorem q_shift_model : bpp (xiT ξS wS) true = xor (bpp ξS true) (pageBeta ξS wS true) := by decide

theorem q_shift_value : bpp (xiT ξS wS) true = false ∧ bpp ξS true = true ∧ pageBeta ξS wS true = true := by
  decide

/-- `β` without `e(v, gv)` -/
theorem mutant_beta : bpp (xiT ξS wS) true ≠ xor (bpp ξS true) (e (ξS true) (vadd (gact true wS) wS)) := by
  decide

/-- `ξ' ≠ ξ` at 2 (`ξ' = ψ (0, 1, 1)`, `e(v₀, w₀) = 1`): `M ≠ M'' + ψ ∪ b̃` at `(2, 1)` -/
def ξ'M : GM → V := fun g => sc (ψM g) w0B

theorem mutant_split : Mstar ψM bM cM ξ'M p2 g1 ≠
    xor (Mpp ψM cM ξM p2 g1) (cupPsiS ψM (fun z => xor (bM z) (bpp ξM z)) p2 g1) := by decide

/-- `b̃ = ⌊n/2⌋` is not a character: `ψ ∪ b̃` is not a cocycle -/
theorem mutant_char : dT (cupPsiS ψM (fun g => decide (g.1.val / 2 = 1))) g1 g1 g1 = true := by decide

end CochainMutants

end ThetaLaws.Ternary.InertBaseEps

#print axioms ThetaLaws.Ternary.InertBaseEps.qf_add
#print axioms ThetaLaws.Ternary.InertBaseEps.d_qxi
#print axioms ThetaLaws.Ternary.InertBaseEps.q_shift
#print axioms ThetaLaws.Ternary.InertBaseEps.Mpp_tilde
#print axioms ThetaLaws.Ternary.InertBaseEps.dMpp
#print axioms ThetaLaws.Ternary.InertBaseEps.places_eps
#print axioms ThetaLaws.Ternary.InertBaseEps.hpsi_of_cup
#print axioms ThetaLaws.Ternary.InertBaseEps.prop5_inv
#print axioms ThetaLaws.Ternary.InertBaseEps.prop5
#print axioms ThetaLaws.Ternary.InertBaseEps.model_eps
#print axioms ThetaLaws.Ternary.InertBaseEps.b1_B2_noeps
#print axioms ThetaLaws.Ternary.InertBaseEps.model_prop5
#print axioms ThetaLaws.Ternary.InertBaseEps.model_b1_noeps
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_l
#print axioms ThetaLaws.Ternary.InertBaseEps.model_Phi2
#print axioms ThetaLaws.Ternary.InertBaseEps.model_tilde
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_alt
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_recip
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_psi
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_cellT
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_cellI
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_oth
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_ps
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_q_zero
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_q_linear
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_beta
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_split
#print axioms ThetaLaws.Ternary.InertBaseEps.mutant_char
