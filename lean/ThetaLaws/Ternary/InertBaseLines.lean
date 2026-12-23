import ThetaLaws.Ternary.InertBaseHalves

/-!
# Lemma 8 of `inert-base-3.md`: the lines at `d`

`proofs/inert-base-3.md`, Lemma 8. `K_d = ℚ_d(√-d)` is totally ramified over `ℚ_d`, with uniformizer `π`, `π² = -d`.
`Q = ℚ_d^×/□` and `K = K_d^×/□ = {1, u, π, uπ}` are finite abelian groups (`AGrp` of `InertBaseHalves.lean`; every
element has order 2), `u` a unit nonsquare of `ℚ_d`, still a nonsquare in `K_d`. The valuation parities `vQ`, `vK`
are homomorphisms, with `vK u = 0`, `vK π = 1`.

`LHyp` holds the data of the page:

* `K_all`: `K = {1, u, π, uπ}`; `emb : Q → K` is the inclusion of the classes with `emb u = u` and even valuation
  (`vK_emb`: `v_π = 2 v_d` on `ℚ_d`); `nm : K → Q` is the norm, a homomorphism with `v_d(N x) = v_π(x)` (`vnm`,
  as `e = 2`, `f = 1`) and `N x = x²` on `ℚ_d` (`nm_emb`);
* `D` is the class of a nonsquare unit, `D = u` (`hD`);
* `β = θ₁ - θ₂ ∈ K` with the classes `(Nβ, β)` of `T₁` and `(N(Dβ), Dβ)` of `T₁^{(D)}` in `Q × K` nonzero
  (`tU_ne`, `tL_ne`: Step (a), from `c_d = 2`).

The proof of the page:

* `pair_zero_iff`: a pair `(N b, b)` is 0 exactly where `b` is a square;
* `lemma8_odd`: `vK β = 1`. If `vK β = 0` then `β ∈ {1, u}`, `β ≠ 1`, so `β = u`, and `D β = u u = 1`, so the class of
  `T₁^{(D)}` is 0;
* `lemma8_U`, `lemma8_Λ`: every nonzero element of `U_d = {0, (Nβ, β)}` and of `Λ_d = {0, (N(Dβ), Dβ)}` has odd valuation at
  `w_b` (`vQ` of the first coordinate) and at `w_a` (`vK` of the second);
* `lemma8_lam`: for a class `ξ'` of `G_T` at `d`, which lies in `Λ_d` (`cls`), `λ_d(ξ') = [ξ' ≠ 0]` is 1 exactly where
  `v_{w_b}(ξ')` is odd and exactly where `v_{w_a}(ξ')` is odd, and the two valuations have the same parity.

`modelK m b lam` (`m = [-1 nonsquare in ℚ_d]`, so `emb d = u^m`; `β = π` for `b = 0` and `uπ` for `b = 1`; `lam` is `λ_d(ξ')`) meets every
hypothesis, at all eight combinations. Three mutants drop one hypothesis on a model and the conclusion fails: `mutant_noTD` (the class of
`T₁^{(D)}` allowed to be 0, `β = u`), `mutant_noT1` (the class of `T₁` allowed to be 0, `β = 1`) and `mutant_split`
(`u` a square in `K_d`, `emb u = 1`). Not proved: the hypotheses themselves, `tU_ne` and `tL_ne` in particular.
-/

namespace ThetaLaws.Ternary.InertBaseLines

open ThetaLaws.Ternary.InertBaseHalves
open AGrp

structure LHyp (Q K : Type) [AGrp Q] [AGrp K] where
  uK : K
  piK : K
  K_all : ∀ x : K, x = zero ∨ x = uK ∨ x = piK ∨ x = add uK piK
  K_dbl : ∀ x : K, add x x = zero
  vK : K → Bool
  vK_add : ∀ x y, vK (add x y) = xor (vK x) (vK y)
  vK_u : vK uK = false
  vK_pi : vK piK = true
  vQ : Q → Bool
  vQ_add : ∀ x y, vQ (add x y) = xor (vQ x) (vQ y)
  nm : K → Q
  nm_add : ∀ x y, nm (add x y) = add (nm x) (nm y)
  vnm : ∀ x, vQ (nm x) = vK x
  emb : Q → K
  emb_add : ∀ x y, emb (add x y) = add (emb x) (emb y)
  vK_emb : ∀ x, vK (emb x) = false
  nm_emb : ∀ x, nm (emb x) = add x x
  uQ : Q
  emb_u : emb uQ = uK
  D : Q
  hD : D = uQ
  β : K
  tU_ne : ¬ (nm β = zero ∧ β = zero)
  tL_ne : ¬ (nm (add (emb D) β) = zero ∧ add (emb D) β = zero)
  ξ1 : Q
  ξ2 : K
  lam : Bool
  lam_iff : lam = true ↔ ¬ (ξ1 = zero ∧ ξ2 = zero)
  cls : (ξ1 = zero ∧ ξ2 = zero) ∨ (ξ1 = nm (add (emb D) β) ∧ ξ2 = add (emb D) β)

namespace LHyp
variable {Q K : Type} [AGrp Q] [AGrp K]

theorem nm_zero (H : LHyp Q K) : H.nm zero = zero := by
  have h := H.nm_add zero zero
  rw [zero_add] at h
  exact add_left_cancel (a := H.nm zero) (by rw [add_zero]; exact h.symm)

theorem vK_zero (H : LHyp Q K) : H.vK zero = false := by
  have h := H.vK_add zero zero
  rw [zero_add] at h
  cases hz : H.vK zero <;> rw [hz] at h <;> simp at h

/-- a pair `(N b, b)` is 0 exactly where `b` is a square -/
theorem pair_zero_iff (H : LHyp Q K) (b : K) : (H.nm b = zero ∧ b = zero) ↔ b = zero :=
  ⟨fun h => h.2, fun h => ⟨by rw [h]; exact H.nm_zero, h⟩⟩

/-- `v_{w_a}(β)` is odd -/
theorem lemma8_odd (H : LHyp Q K) : H.vK H.β = true := by
  have h1 : H.β ≠ zero := fun h => H.tU_ne ((H.pair_zero_iff _).mpr h)
  have h2 : add (H.emb H.D) H.β ≠ zero := fun h => H.tL_ne ((H.pair_zero_iff _).mpr h)
  cases hv : H.vK H.β
  · exfalso
    rcases H.K_all H.β with h | h | h | h
    · exact h1 h
    · apply h2
      rw [h, H.hD, H.emb_u]
      exact H.K_dbl _
    · rw [h, H.vK_pi] at hv; exact Bool.noConfusion hv
    · rw [h, H.vK_add, H.vK_u, H.vK_pi] at hv; exact Bool.noConfusion hv
  · rfl

/-- the valuation of `Dβ` at `w_a` is odd too, as `D` is a unit -/
theorem vK_Dβ (H : LHyp Q K) : H.vK (add (H.emb H.D) H.β) = true := by
  rw [H.vK_add, H.vK_emb, H.lemma8_odd]; rfl

/-- `v_{w_b}(f'(θ₁)) = v_d(Nβ)` is odd -/
theorem vQ_Nβ (H : LHyp Q K) : H.vQ (H.nm H.β) = true := by rw [H.vnm, H.lemma8_odd]

/-- every nonzero class of `U_d = {0, (Nβ, β)}` has odd valuation at `w_b` and `w_a` -/
theorem lemma8_U (H : LHyp Q K) (x : Q × K) (hx : x = (zero, zero) ∨ x = (H.nm H.β, H.β)) :
    ¬ x = (zero, zero) → H.vQ x.1 = true ∧ H.vK x.2 = true := by
  intro hne
  rcases hx with h | h
  · exact absurd h hne
  · subst h; exact ⟨H.vQ_Nβ, H.lemma8_odd⟩

/-- every nonzero class of `Λ_d = {0, (N(Dβ), Dβ)}` has odd valuation at `w_b` and `w_a` -/
theorem lemma8_Λ (H : LHyp Q K) (x : Q × K)
    (hx : x = (zero, zero) ∨ x = (H.nm (add (H.emb H.D) H.β), add (H.emb H.D) H.β)) :
    ¬ x = (zero, zero) → H.vQ x.1 = true ∧ H.vK x.2 = true := by
  intro hne
  rcases hx with h | h
  · exact absurd h hne
  · subst h; exact ⟨by rw [H.vnm]; exact H.vK_Dβ, H.vK_Dβ⟩

/-- `λ_d(ξ') = 1` exactly where `v_{w_b}(ξ')` is odd, exactly where `v_{w_a}(ξ')` is odd, and the two have the same
parity -/
theorem lemma8_lam (H : LHyp Q K) :
    (H.lam = true ↔ H.vQ H.ξ1 = true) ∧ (H.lam = true ↔ H.vK H.ξ2 = true) ∧ H.vQ H.ξ1 = H.vK H.ξ2 := by
  have key : (H.ξ1 = zero ∧ H.ξ2 = zero) → H.vK H.ξ2 = false := fun h => by rw [h.2]; exact H.vK_zero
  rcases H.cls with h | ⟨h1, h2⟩
  · have hl : H.lam = false := by
      cases hl : H.lam
      · rfl
      · exact absurd h (H.lam_iff.mp hl)
    have hq : H.vQ H.ξ1 = false := by
      rw [h.1, show (zero : Q) = H.nm zero from H.nm_zero.symm, H.vnm]; exact H.vK_zero
    rw [hl, hq, key h]
    simp
  · have hne : ¬ (H.ξ1 = zero ∧ H.ξ2 = zero) := by
      intro h
      apply H.tL_ne
      rw [← h1, ← h2]; exact h
    have hl : H.lam = true := H.lam_iff.mpr hne
    have hq : H.vQ H.ξ1 = true := by rw [h1, H.vnm]; exact H.vK_Dβ
    have hk : H.vK H.ξ2 = true := by rw [h2]; exact H.vK_Dβ
    rw [hl, hq, hk]
    simp

end LHyp

/-! ## Models: `ℚ_d^×/□ = K_d^×/□ = {1, u, d or π, ud or uπ}` as `Fin 2 × Fin 2` (unit flag, valuation parity) -/

section Models

abbrev Cl := Fin 2 × Fin 2

def vp (x : Cl) : Bool := decide (x.2 = 1)

def emb' (m : Fin 2) (x : Cl) : Cl := (x.1 + m * x.2, 0)

def nm' (x : Cl) : Cl := (0, x.2)

theorem vp_add : ∀ x y : Cl, vp (AGrp.add x y) = xor (vp x) (vp y) := by
  rintro ⟨a, b⟩ ⟨c, e⟩; revert a b c e; decide

theorem nm'_add : ∀ x y : Cl, nm' (AGrp.add x y) = AGrp.add (nm' x) (nm' y) := by
  rintro ⟨a, b⟩ ⟨c, e⟩; revert a b c e; decide

theorem emb'_add : ∀ (m : Fin 2) (x y : Cl), emb' m (AGrp.add x y) = AGrp.add (emb' m x) (emb' m y) := by
  intro m; rintro ⟨a, b⟩ ⟨c, e⟩; revert m a b c e; decide

theorem nm_emb' : ∀ (m : Fin 2) (x : Cl), nm' (emb' m x) = AGrp.add x x := by
  intro m; rintro ⟨a, b⟩; revert m a b; decide

theorem vp_emb' : ∀ (m : Fin 2) (x : Cl), vp (emb' m x) = false := by
  intro m; rintro ⟨a, b⟩; revert m a b; decide

/-- the model at `m = [-1 nonsquare in ℚ_d]` (`m = 1` at `d = 43, 163`) with `β = π` (`b = 0`) or `uπ` (`b = 1`), `D = u`,
and `ξ' = 0` or the generator of `Λ_d` -/
def modelK (m b : Fin 2) (lam : Bool) : LHyp Cl Cl where
  uK := (1, 0)
  piK := (0, 1)
  K_all := by rintro ⟨a, c⟩; revert a c; decide
  K_dbl := by rintro ⟨a, c⟩; revert a c; decide
  vK := vp
  vK_add := vp_add
  vK_u := by decide
  vK_pi := by decide
  vQ := vp
  vQ_add := vp_add
  nm := nm'
  nm_add := nm'_add
  vnm := by rintro ⟨a, c⟩; revert a c; decide
  emb := emb' m
  emb_add := emb'_add m
  vK_emb := vp_emb' m
  nm_emb := nm_emb' m
  uQ := (1, 0)
  emb_u := by revert m; decide
  D := (1, 0)
  hD := rfl
  β := (b, 1)
  tU_ne := by revert m b; decide
  tL_ne := by revert m b; decide
  ξ1 := if lam then (0, 1) else (0, 0)
  ξ2 := if lam then AGrp.add (emb' m (1, 0)) (b, 1) else (0, 0)
  lam := lam
  lam_iff := by revert m b lam; decide
  cls := by revert m b lam; decide

theorem model_odd : ∀ (m b : Fin 2) (lam : Bool), (modelK m b lam).vK (modelK m b lam).β = true := by
  intro m b lam; exact (modelK m b lam).lemma8_odd

theorem model_lam : ∀ (m b : Fin 2) (lam : Bool), ((modelK m b lam).lam = true ↔
    (modelK m b lam).vQ (modelK m b lam).ξ1 = true) := by
  intro m b lam; exact (modelK m b lam).lemma8_lam.1

/-- `β = u`: `T₁` is not a square class, `T₁^{(D)}` is 0, and `v_{w_a}(β)` is even -/
theorem mutant_noTD : ∀ m : Fin 2, ¬ (nm' ((1, 0) : Cl) = (0, 0) ∧ ((1, 0) : Cl) = (0, 0)) ∧ vp ((1, 0) : Cl) = false ∧
    (nm' (AGrp.add (emb' m (1, 0)) (1, 0)) = (0, 0) ∧ AGrp.add (emb' m (1, 0)) ((1, 0) : Cl) = (0, 0)) := by decide

/-- `β = 1`: the class of `T₁` is 0, that of `T₁^{(D)}` is not, and `v_{w_a}(β)` is even -/
theorem mutant_noT1 : ∀ m : Fin 2, (nm' ((0, 0) : Cl) = (0, 0) ∧ ((0, 0) : Cl) = (0, 0)) ∧ vp ((0, 0) : Cl) = false ∧
    ¬ (nm' (AGrp.add (emb' m (1, 0)) (0, 0)) = (0, 0) ∧ AGrp.add (emb' m (1, 0)) ((0, 0) : Cl) = (0, 0)) := by decide

/-- `u` a square in `K_d` (`emb` is trivial, so `emb u ≠ u`): `β = u` has both classes nonzero and even valuation -/
theorem mutant_split : ¬ (nm' ((1, 0) : Cl) = (0, 0) ∧ ((1, 0) : Cl) = (0, 0)) ∧
    ¬ (nm' (AGrp.add (0, 0) (1, 0)) = (0, 0) ∧ AGrp.add ((0, 0) : Cl) (1, 0) = (0, 0)) ∧ vp ((1, 0) : Cl) = false := by
  decide

end Models

end ThetaLaws.Ternary.InertBaseLines

#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.nm_zero
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.vK_zero
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.pair_zero_iff
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.lemma8_odd
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.vK_Dβ
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.vQ_Nβ
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.lemma8_U
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.lemma8_Λ
#print axioms ThetaLaws.Ternary.InertBaseLines.LHyp.lemma8_lam
#print axioms ThetaLaws.Ternary.InertBaseLines.vp_add
#print axioms ThetaLaws.Ternary.InertBaseLines.nm'_add
#print axioms ThetaLaws.Ternary.InertBaseLines.emb'_add
#print axioms ThetaLaws.Ternary.InertBaseLines.nm_emb'
#print axioms ThetaLaws.Ternary.InertBaseLines.vp_emb'
#print axioms ThetaLaws.Ternary.InertBaseLines.modelK
#print axioms ThetaLaws.Ternary.InertBaseLines.model_odd
#print axioms ThetaLaws.Ternary.InertBaseLines.model_lam
#print axioms ThetaLaws.Ternary.InertBaseLines.mutant_noTD
#print axioms ThetaLaws.Ternary.InertBaseLines.mutant_noT1
#print axioms ThetaLaws.Ternary.InertBaseLines.mutant_split
