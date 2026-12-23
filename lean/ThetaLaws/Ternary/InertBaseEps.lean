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
containing `h`, `M''(g, h) = 0` (`Mpp_zero`). Where `ξ' = ξ`, `M = M'' + ψ ∪ b̃` with `b̃ = b + b''` (`M_split`), and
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

/-- where `ξ' = ξ`: `M = M'' + ψ ∪ b̃` with `b̃ = b + b''` -/
theorem M_split (ψ : G → Bool) (b : G → Bool) (c ξ ξ' : G → V) (g h : G) (hh : ξ' h = ξ h) :
    Mstar ψ b c ξ' g h = xor (Mpp ψ c ξ g h) (cupPsiS ψ (fun z => xor (b z) (bpp ξ z)) g h) := by
  unfold Mstar Mpp cupPsiS cup11
  rw [hh]
  generalize ψ g = p; generalize b h = a; generalize bpp ξ h = a'
  generalize e (c g) (gact g (ξ h)) = x
  revert p a a' x; decide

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
    exact ssum_congr (fun v hv => by cases hp : isP v <;> simp [hcellI v hv])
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

end Places

end ThetaLaws.Ternary.InertBaseEps
