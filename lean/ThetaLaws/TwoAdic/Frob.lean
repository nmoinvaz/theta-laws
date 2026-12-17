import ThetaLaws.TwoAdic.Form

/-!
# The Frobenius on forms

`frobF` applies `x ↦ x²` to every entry of a form, and `frobR` to a realization. The realized matrix of `frobF F`
under `frobR ρ` is that of `F` under `ρ` with every entry squared, so its kernel is the image of `F`'s under the
bijection `z ↦ z²` (`frob_kerN`). Over `𝔽₂` the Frobenius is the identity.
-/

namespace ThetaLaws.TwoAdic

section
variable {K : Type} [DecidableEq K] [Fld2 K]

def frobV (v : List K) : List K := v.map Fld2.frob

/-- every entry squared -/
def frobF (F : Form K) : Form K where
  d := F.d
  s := frobV F.s
  sigma := frobV F.sigma
  S := frobV F.S
  Phi := F.Phi.map frobV
  Psi := F.Psi.map frobV
  C := F.C.map frobV
  zero := F.zero

/-- the realization squared -/
def frobR (ρ : Real K) : Real K := { k := ρ.k, e := fun j i => Fld2.frob (ρ.e j i), A := fun i l => Fld2.frob (ρ.A i l) }

theorem getK_frobV (v : List K) (i : Nat) : getK (frobV v) i = Fld2.frob (getK v i) := by
  simp only [getK, frobV]
  rw [← Fld2.frob_zero (K := K), getD_map', Fld2.frob_zero]

theorem frob_sumN (n : Nat) (f : Nat → K) : Fld2.frob (sumN n f) = sumN n (fun i => Fld2.frob (f i)) := by
  induction n with
  | zero => exact Fld2.frob_zero
  | succ n ih => simp only [sumN]; rw [Fld2.frob_add, ih]

theorem frob_eq_zero (x : K) : Fld2.frob x = 0 ↔ x = 0 := by
  constructor
  · intro h; rw [← Fld2.frob_frob x, h, Fld2.frob_zero]
  · intro h; rw [h, Fld2.frob_zero]

theorem vecOf_frob (d : Nat) (ρ : Real K) (f : List K) (i : Nat) :
    vecOf d (frobR ρ) (frobV f) i = Fld2.frob (vecOf d ρ f i) := by
  simp only [vecOf, frob_sumN, Fld2.frob_mul, getK_frobV]
  rfl

theorem getD_frobV (L : List (List K)) (c : Nat) : (L.map frobV).getD c [] = frobV (L.getD c []) :=
  getD_map' L frobV c []

theorem frobF_phi (F : Form K) (c : Nat) : (frobF F).phi c = frobV (F.phi c) := getD_frobV F.Phi c

theorem frobF_psi (F : Form K) (r : Nat) : (frobF F).psi r = frobV (F.psi r) := getD_frobV F.Psi r

theorem frobF_ent (F : Form K) (r c : Nat) : (frobF F).ent r c = Fld2.frob (F.ent r c) := by
  show getM (F.C.map frobV) r c = _
  simp only [getM]
  rw [getD_frobV, getK_frobV]
  rfl

theorem frobF_p (F : Form K) : (frobF F).p = F.p := by simp [Form.p, frobF]
theorem frobF_q (F : Form K) : (frobF F).q = F.q := by simp [Form.q, frobF]

theorem frob_valid {F : Form K} {ρ : Real K} (hv : Valid F ρ) : Valid (frobF F) (frobR ρ) := by
  refine ⟨fun i hi => ?_, fun l hl => ?_, fun j hj => ?_⟩
  · show sumN ρ.k (fun l => Fld2.frob (ρ.A i l)) = vecOf F.d (frobR ρ) (frobV F.s) i
    rw [← frob_sumN, hv.rows i hi, vecOf_frob]
  · show sumN ρ.k (fun i => Fld2.frob (ρ.A i l)) = vecOf F.d (frobR ρ) (frobV F.sigma) l
    rw [← frob_sumN, hv.cols l hl, vecOf_frob]
  · show sumN ρ.k (fun i => Fld2.frob (ρ.e j i)) = getK (frobV F.S) j
    rw [← frob_sumN, hv.sums j hj, getK_frobV]

theorem frob_kerB (F : Form K) (ρ : Real K) (z : List K) : kerB (frobF F) (frobR ρ) z = kerB F ρ (frobV z) := by
  apply Bool.eq_iff_iff.mpr
  rw [kerB_iff, kerB_iff, frobF_p, frobF_q]
  have hz : ∀ l, getK z l = Fld2.frob (getK (frobV z) l) := fun l => by rw [getK_frobV, Fld2.frob_frob]
  have e1 : ∀ i, primeEv (frobF F).d F.p (frobR ρ) (frobF F).phi i z =
      Fld2.frob (primeEv F.d F.p ρ F.phi i (frobV z)) := by
    intro i
    simp only [primeEv, Fld2.frob_add, frob_sumN, Fld2.frob_mul]
    congr 1
    · exact sumN_congr fun l _ => by rw [hz l]; rfl
    · exact sumN_congr fun c _ => by rw [frobF_phi, vecOf_frob, getK_frobV, Fld2.frob_frob]; rfl
  have e2 : ∀ r, rowEv (frobF F).d F.p (frobR ρ) ((frobF F).psi r) ((frobF F).ent r) z =
      Fld2.frob (rowEv F.d F.p ρ (F.psi r) (F.ent r) (frobV z)) := by
    intro r
    simp only [rowEv, Fld2.frob_add, frob_sumN, Fld2.frob_mul]
    congr 1
    · exact sumN_congr fun l _ => by rw [frobF_psi, hz l]; exact congrArg (· * _) (vecOf_frob _ _ _ _)
    · exact sumN_congr fun c _ => by rw [frobF_ent, getK_frobV, Fld2.frob_frob]; rfl
  simp only [e1, e2, frob_eq_zero]
  rfl

theorem frobV_frobV (z : List K) : frobV (frobV z) = z := by
  simp [frobV, List.map_map, Function.comp_def, Fld2.frob_frob]

/-- **Squaring every entry keeps the count** -/
theorem frob_kerN (F : Form K) (ρ : Real K) : kerN (frobF F) (frobR ρ) = kerN F ρ := by
  unfold kerN
  rw [frobF_p]
  show (allVecs (ρ.k + F.p)).countP (kerB (frobF F) (frobR ρ)) = _
  rw [countP_congr fun z _ => frob_kerB F ρ z]
  exact countP_bij frobV frobV (fun v hv => by simp [frobV, hv]) (fun v hv => by simp [frobV, hv])
    (fun v _ => frobV_frobV v) (fun v _ => frobV_frobV v) (kerB F ρ)

end

end ThetaLaws.TwoAdic
