import ThetaLaws.TwoAdic.Form

/-!
# A shear of the first border column keeps the kernel

`kerN_shear`: let a second realized form have the core `A + φ₀ δᵀ`, with `φ₀` the first border column on the primes,
each border row moved by its corner entry in that column times `δ`, and the rest equal. Then the two kernels have one
size: `z ↦ z + (δ·x) e_k`, which adds `Σ δ_l x_l` to the first border coordinate, carries one onto the other, and is
its own inverse in characteristic 2.
-/

namespace ThetaLaws.TwoAdic

section
variable {K : Type} [DecidableEq K] [Fld2 K]

/-- `Σ_(l < k) δ_l z_l` -/
def dotX (k : Nat) (δ : Nat → K) (z : List K) : K := sumN k fun l => δ l * getK z l

/-- `z` with `δ·x` added to coordinate `k`, the first border column -/
def shear (k n : Nat) (δ : Nat → K) (z : List K) : List K :=
  tab n fun i => if i = k then getK z k + dotX k δ z else getK z i

theorem shear_low {k n : Nat} (hkn : k < n) (δ : Nat → K) (z : List K) {i : Nat} (hi : i < k) :
    getK (shear k n δ z) i = getK z i := by
  simp only [shear, getK_tab, show i < n by omega, show i ≠ k by omega, ↓reduceIte]

theorem dotX_shear {k n : Nat} (hkn : k < n) (δ : Nat → K) (z : List K) :
    dotX k δ (shear k n δ z) = dotX k δ z :=
  sumN_congr fun l hl => by rw [shear_low hkn δ z hl]

theorem shear_border {k n : Nat} (δ : Nat → K) (z : List K) {c : Nat} (hc : k + c < n) :
    getK (shear k n δ z) (k + c) = getK z (k + c) + (if c = 0 then dotX k δ z else 0) := by
  simp only [shear, getK_tab, hc, ↓reduceIte]
  by_cases h : c = 0
  · subst h; simp
  · simp only [show k + c ≠ k by omega, h, ↓reduceIte, add_zero']

theorem shear_shear {k n : Nat} (hkn : k < n) (δ : Nat → K) {z : List K} (hz : z.length = n) :
    shear k n δ (shear k n δ z) = z := by
  apply eq_of_getK (length_tab _ _) hz
  intro i hi
  by_cases h : i = k
  · subst h
    have e := shear_border (k := i) (n := n) δ (shear i n δ z) (c := 0) (by omega)
    have e2 := shear_border (k := i) (n := n) δ z (c := 0) (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at e e2
    refine e.trans ?_
    rw [e2, dotX_shear hkn, add_add_cancel]
  · simp only [shear, getK_tab, hi, h, ↓reduceIte]

theorem length_shear (k n : Nat) (δ : Nat → K) (z : List K) : (shear k n δ z).length = n := length_tab _ _

/-- the border sum at the sheared vector: the old sum and `g₀ (δ·x)` -/
theorem sum_border_shear {k p : Nat} (hp : 0 < p) (δ : Nat → K) (z : List K) (g : Nat → K) :
    sumN p (fun c => g c * getK (shear k (k + p) δ z) (k + c)) =
      sumN p (fun c => g c * getK z (k + c)) + g 0 * dotX k δ z := by
  rw [sumN_congr (g := fun c => g c * getK z (k + c) + (if c = 0 then g c * dotX k δ z else 0)) fun c hc => by
    rw [shear_border δ z (by omega), Fld2.mul_add]
    by_cases h : c = 0 <;> simp [h, mul_zero']]
  rw [sumN_add, sumN_single hp (fun c => if c = 0 then g c * dotX k δ z else 0) (fun c _ h => by simp [h])]
  simp

/-- the prime part at the sheared vector -/
theorem sum_low_shear {k n : Nat} (hkn : k < n) (δ : Nat → K) (z : List K) (a : Nat → K) :
    sumN k (fun l => a l * getK (shear k n δ z) l) = sumN k (fun l => a l * getK z l) :=
  sumN_congr fun l hl => by rw [shear_low hkn δ z hl]

/-- **The shear keeps the kernel size** -/
theorem kerN_shear {F G : Form K} {ρ ρ' : Real K} (δ : Nat → K)
    (hk : ρ'.k = ρ.k) (hp : G.p = F.p) (hq : G.q = F.q) (hp0 : 0 < F.p)
    (hA : ∀ i l, i < ρ.k → l < ρ.k → ρ'.A i l = ρ.A i l + vecOf F.d ρ (F.phi 0) i * δ l)
    (hphi : ∀ c i, c < F.p → i < ρ.k → vecOf G.d ρ' (G.phi c) i = vecOf F.d ρ (F.phi c) i)
    (hpsi : ∀ r l, r < F.q → l < ρ.k → vecOf G.d ρ' (G.psi r) l = vecOf F.d ρ (F.psi r) l + F.ent r 0 * δ l)
    (hent : ∀ r c, r < F.q → c < F.p → G.ent r c = F.ent r c) :
    kerN G ρ' = kerN F ρ := by
  unfold kerN
  rw [hk, hp]
  have hkn : ρ.k < ρ.k + F.p := by omega
  rw [← countP_bij (n := ρ.k + F.p) (shear ρ.k (ρ.k + F.p) δ) (shear ρ.k (ρ.k + F.p) δ)
    (fun v _ => length_shear _ _ _ v) (fun v _ => length_shear _ _ _ v)
    (fun v hv => shear_shear hkn δ hv) (fun v hv => shear_shear hkn δ hv) (kerB G ρ')]
  apply countP_congr
  intro z _
  have hprime : ∀ i, i < ρ.k →
      primeEv G.d G.p ρ' G.phi i (shear ρ.k (ρ.k + F.p) δ z) = primeEv F.d F.p ρ F.phi i z := by
    intro i hi
    simp only [primeEv, hk, hp]
    rw [sum_low_shear hkn, sum_border_shear hp0,
      sumN_congr (g := fun l => ρ.A i l * getK z l + vecOf F.d ρ (F.phi 0) i * (δ l * getK z l)) fun l hl => by
        rw [hA i l hi hl, add_mul', Fld2.mul_assoc],
      sumN_congr (n := F.p) (g := fun c => vecOf F.d ρ (F.phi c) i * getK z (ρ.k + c)) fun c hc => by
        rw [hphi c i hc hi],
      hphi 0 i hp0 hi, sumN_add, ← mul_sumN]
    simp only [dotX]
    generalize sumN ρ.k (fun l => ρ.A i l * getK z l) = a
    generalize sumN F.p (fun c => vecOf F.d ρ (F.phi c) i * getK z (ρ.k + c)) = b
    generalize vecOf F.d ρ (F.phi 0) i * sumN ρ.k (fun l => δ l * getK z l) = e
    rw [Fld2.add_assoc, Fld2.add_comm e, ← Fld2.add_assoc, Fld2.add_assoc, add_add_cancel]
  have hrow : ∀ r, r < F.q →
      rowEv G.d G.p ρ' (G.psi r) (G.ent r) (shear ρ.k (ρ.k + F.p) δ z) = rowEv F.d F.p ρ (F.psi r) (F.ent r) z := by
    intro r hr
    simp only [rowEv, hk, hp]
    rw [sum_low_shear hkn, sum_border_shear hp0,
      sumN_congr (g := fun l => vecOf F.d ρ (F.psi r) l * getK z l + F.ent r 0 * (δ l * getK z l)) fun l hl => by
        rw [hpsi r l hr hl, add_mul', Fld2.mul_assoc],
      sumN_congr (n := F.p) (g := fun c => F.ent r c * getK z (ρ.k + c)) fun c hc => by
        rw [hent r c hr hc],
      hent r 0 hr hp0, sumN_add, ← mul_sumN]
    simp only [dotX]
    generalize sumN ρ.k (fun l => vecOf F.d ρ (F.psi r) l * getK z l) = a
    generalize sumN F.p (fun c => F.ent r c * getK z (ρ.k + c)) = b
    generalize F.ent r 0 * sumN ρ.k (fun l => δ l * getK z l) = e
    rw [Fld2.add_assoc, Fld2.add_comm e, ← Fld2.add_assoc, Fld2.add_assoc, add_add_cancel]
  apply Bool.eq_iff_iff.mpr
  rw [kerB_iff, kerB_iff, hk, hq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨fun i hi => (hprime i hi) ▸ h1 i hi, fun r hr => (hrow r hr) ▸ h2 r hr⟩
  · intro ⟨h1, h2⟩
    exact ⟨fun i hi => (hprime i hi).symm ▸ h1 i hi, fun r hr => (hrow r hr).symm ▸ h2 r hr⟩

end

end ThetaLaws.TwoAdic
