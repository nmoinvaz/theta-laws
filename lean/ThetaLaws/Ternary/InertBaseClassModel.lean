import ThetaLaws.Ternary.InertBaseVal

/-!
# A model of `PHyp` at `ℚ(i)/ℚ`, with `h90` from Hilbert 90

`proofs/inert-base-3.md`, Proposition 7. `PHyp` of `InertBaseTerm.lean` holds the data of the page, with `h90` (the class of
`x ∈ F^×/□` of norm 0 in `L^×/□` is `j l`) as one of its fields. Here `L = ℚ`, `δ = -1`, `F = ℚ(i)`:

* `X = ClF ℚ (-1)` is `F^×/F^{×2}` and `A = ClL ℚ` is `L^×/L^{×2}`, the full square-class groups of
  `InertBaseClass.lean` (not those of `S`-units), with `j` and `N_{F/L}` induced by `l ↦ (l, 0)` and the norm;
* `h90` is `InertBaseClass.h90_cl`, which is `InertBaseTerm.h90_class` applied to the quotient maps, with
  `InertBaseHilb.hilbert90` and `sq_class` as input;
* `v1, v1'` are the parities of the valuations at `2 + i` and `2 - i`, the primes over `w_b = 5`; `v2, v2'` those at
  `3 + 2i` and `3 - 2i`, over `w_a = 13` (`InertBaseVal.lean`); `vb = v1 ∘ j` and `va = v2 ∘ j`, so `vb l` is the parity of
  `v_5(l)` and `va l` that of `v_13(l)`;
* `split`: `v_{π̄}(l) = v_π(l)` for `l ∈ ℚ^×`, as `l` is its own conjugate (`parF_conj_real`); `nF_v`: `v_π(x x̄) =
  v_π(x) + v_{π̄}(x)` (`parF_norm`); `d = 5` has `v_5 = 1` and `v_13 = 0` (`parF_five_a`, `parF_five_b`);
* `flag = false` and `c = 0`.

`modelQi : PHyp XQ AQ` has every field proved, with no hypothesis on `h90`.

See `docs/lean-ternary-2.md`.
-/

namespace ThetaLaws.Ternary.InertBaseClassModel

open ThetaLaws.Congruent ThetaLaws.Ternary.InertBaseHilb ThetaLaws.Ternary.InertBaseHalves
  ThetaLaws.Ternary.InertBaseTerm ThetaLaws.Ternary.InertBaseClass ThetaLaws.Ternary.InertBaseVal
open AGrp GI

/-- `ℚ(i)^×/□` -/
abbrev XQ := ClF Rat (-1) hδQ

/-- `ℚ^×/□` -/
abbrev AQ := ClL Rat

/-- the parity of the valuation at `π`, on `ℚ(i)^×/□` -/
noncomputable def vcl (π : GI) (hπ : PrimeEl π) : XQ → Bool :=
  Quotient.lift (fun x : FU Rat => parF π x.1) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, b, ha, hb, h⟩
    exact parF_equiv hπ hx hy ha hb h)

theorem vcl_add (π : GI) (hπ : PrimeEl π) (x y : XQ) :
    vcl π hπ (AGrp.add x y) = xor (vcl π hπ x) (vcl π hπ y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  exact parF_mul hπ x.2 y.2

theorem parF_conj_real {π : GI} (hπ : PrimeEl π) (hπ' : PrimeEl (conj π)) {l : Rat} (hl : l ≠ 0) :
    parF (conj π) (l, 0) = parF π (l, 0) := by
  have hx : ((l, (0 : Rat)) : Rat × Rat) ≠ (0, 0) := fun h => hl (congrArg Prod.fst h)
  have h := vF_conj hπ hπ' hx
  have e : fc ((l, (0 : Rat)) : Rat × Rat) = (l, 0) := by simp [fc]
  rw [e] at h
  unfold parF
  rw [h]

theorem parF_norm {π : GI} (hπ : PrimeEl π) (hπ' : PrimeEl (conj π)) {x : Rat × Rat} (hx : x ≠ (0, 0)) :
    parF π (nm (-1) x, 0) = xor (parF π x) (parF (conj π) x) := by
  have hfx : fc x ≠ (0, 0) := fun e => hx (by
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only [fc] at h1 h2
    exact Prod.ext h1 (by grind))
  have e := fm_fc (-1) x
  rw [← e, parF_mul hπ hx hfx]
  congr 1
  have h := vF_conj hπ' (by rw [conj_conj]; exact hπ) hx
  rw [conj_conj] at h
  unfold parF
  rw [h]

noncomputable def modelQi : PHyp XQ AQ where
  X_dbl := fun x => AGrp.neg_add_cancel x
  A_dbl := fun l => AGrp.neg_add_cancel l
  j := jC (-1) hδQ
  j_add := jC_add (-1) hδQ
  nF := nC (-1) hδQ
  nF_add := nC_add (-1) hδQ
  nF_j := nC_jC (-1) hδQ
  h90 := fun x h => h90_cl (-1) hδQ x h
  v1 := vcl ⟨2, 1⟩ pe5a
  v1' := vcl ⟨2, -1⟩ pe5b
  v2 := vcl ⟨3, 2⟩ pe13a
  v2' := vcl ⟨3, -2⟩ pe13b
  v1_add := vcl_add _ pe5a
  v1'_add := vcl_add _ pe5b
  v2_add := vcl_add _ pe13a
  v2'_add := vcl_add _ pe13b
  vb l := vcl ⟨2, 1⟩ pe5a (jC (-1) hδQ l)
  va l := vcl ⟨3, 2⟩ pe13a (jC (-1) hδQ l)
  vb_add := fun l m => by rw [jC_add, vcl_add]
  va_add := fun l m => by rw [jC_add, vcl_add]
  split := by
    intro l
    induction l using Quotient.inductionOn with | _ x =>
    exact ⟨rfl, parF_conj_real (π := ⟨2, 1⟩) pe5a pe5b x.2, rfl, parF_conj_real (π := ⟨3, 2⟩) pe13a pe13b x.2⟩
  nF_v := by
    intro x
    induction x using Quotient.inductionOn with | _ x =>
    exact ⟨(parF_norm (π := ⟨2, 1⟩) pe5a pe5b x.2).symm, (parF_norm (π := ⟨3, 2⟩) pe13a pe13b x.2).symm⟩
  flag := false
  c := AGrp.zero
  d0 := Quotient.mk _ ⟨(5 : Rat), by decide⟩
  vb_d0 := parF_five_a
  va_d0 := parF_five_b

/-- the model is not trivial: `2 + i` has odd valuation at `2 + i` and even at `2 - i` -/
theorem modelQi_v_two_i :
    modelQi.v1 (Quotient.mk _ ⟨((2 : Rat), (1 : Rat)), two_i_ne⟩) = true ∧
      modelQi.v1' (Quotient.mk _ ⟨((2 : Rat), (1 : Rat)), two_i_ne⟩) = false := parF_two_i

end ThetaLaws.Ternary.InertBaseClassModel

#print axioms ThetaLaws.Ternary.InertBaseClassModel.vcl_add
#print axioms ThetaLaws.Ternary.InertBaseClassModel.parF_conj_real
#print axioms ThetaLaws.Ternary.InertBaseClassModel.parF_norm
#print axioms ThetaLaws.Ternary.InertBaseClassModel.modelQi
#print axioms ThetaLaws.Ternary.InertBaseClassModel.modelQi_v_two_i
