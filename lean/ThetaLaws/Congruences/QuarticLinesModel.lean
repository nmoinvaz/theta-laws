import ThetaLaws.Congruences.QuarticLines

/-!
# A model of the hypotheses of Theorem P′ and Corollary F′ at `n = 5`, `b = 7`

`proofs/quartic-lines.md`; `QuarticLines.lean` states the theorems. `Cq` is `𝔽₆₄₁ × 𝔽₆₄₁`, the ring `𝔽₆₄₁ ⊗ ℚ(i)` since
`641 ≡ 1 (mod 64)`: `i = (ι, -ι)` with `ι = 487`, complex conjugation `conj` swaps the coordinates, and `e^{2πik/64}` is
`(ζ^k, ζ^{-k})` with `ζ = 77` of order 64 and `ζ^16 = ι`. The data are those of `π_n = 1 + 2i`, `b = 7`: `f = -4`,
`g = -3`, `e = 1`, `m = 2`, `F = 4`, `ε = -1`, `16F = 64`, `ē = 1`, `n̄ = 13`.

Proved: every numeric hypothesis of `K_sq` holds, among them the value of the Gauss sum `H(0)² = 2i(-4/εe)·64`, the
square root `c`, and that `256 f²` is not a zero divisor; `-w̄` is the one solution of the relation that defines `Mw`
(`mobius_model`); so does every hypothesis of `thmP` and `corF`, with `S` nonzero.
Mutants fail: `H(0)² = -2i·64` fails, `K² n²` with `i^b` for `i^{-b}` fails, and `G(φ)²` with `π̄` for `π` has no root.
-/

namespace ThetaLaws.Congruences.QuarticLinesModel

open Lean.Grind
open Fin.NatCast Fin.IntCast

structure Cq where
  u : Fin 641
  v : Fin 641
deriving DecidableEq

namespace Cq
theorem ext {x y : Cq} (h1 : x.u = y.u) (h2 : x.v = y.v) : x = y := by cases x; cases y; simp_all
instance : Add Cq := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance : Mul Cq := ⟨fun x y => ⟨x.u * y.u, x.v * y.v⟩⟩
instance : Neg Cq := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance : Sub Cq := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance : NatCast Cq := ⟨fun n => ⟨(n : Fin 641), (n : Fin 641)⟩⟩
instance : IntCast Cq := ⟨fun n => ⟨(n : Fin 641), (n : Fin 641)⟩⟩
instance (n : Nat) : OfNat Cq n := ⟨⟨OfNat.ofNat n, OfNat.ofNat n⟩⟩
instance : SMul Nat Cq := ⟨fun n x => ⟨(n : Fin 641), (n : Fin 641)⟩ * x⟩
instance : SMul Int Cq := ⟨fun n x => ⟨(n : Fin 641), (n : Fin 641)⟩ * x⟩
def cpow (x : Cq) : Nat → Cq
  | 0 => ⟨1, 1⟩
  | n + 1 => cpow x n * x
instance : HPow Cq Nat Cq := ⟨cpow⟩

@[simp] theorem add_u (x y : Cq) : (x + y).u = x.u + y.u := rfl
@[simp] theorem add_v (x y : Cq) : (x + y).v = x.v + y.v := rfl
@[simp] theorem mul_u (x y : Cq) : (x * y).u = x.u * y.u := rfl
@[simp] theorem mul_v (x y : Cq) : (x * y).v = x.v * y.v := rfl
@[simp] theorem neg_u (x : Cq) : (-x).u = -x.u := rfl
@[simp] theorem neg_v (x : Cq) : (-x).v = -x.v := rfl
@[simp] theorem sub_u (x y : Cq) : (x - y).u = x.u - y.u := rfl
@[simp] theorem sub_v (x y : Cq) : (x - y).v = x.v - y.v := rfl
@[simp] theorem zero_u : (0 : Cq).u = 0 := rfl
@[simp] theorem zero_v : (0 : Cq).v = 0 := rfl
@[simp] theorem one_u : (1 : Cq).u = 1 := rfl
@[simp] theorem one_v : (1 : Cq).v = 1 := rfl

instance : CommRing Cq where
  add_zero a := ext (by simp <;> grind) (by simp <;> grind)
  add_comm a b := ext (by simp <;> grind) (by simp <;> grind)
  add_assoc a b c := ext (by simp <;> grind) (by simp <;> grind)
  mul_assoc a b c := ext (by simp <;> grind) (by simp <;> grind)
  mul_one a := ext (by simp <;> grind) (by simp <;> grind)
  one_mul a := ext (by simp <;> grind) (by simp <;> grind)
  left_distrib a b c := ext (by simp <;> grind) (by simp <;> grind)
  right_distrib a b c := ext (by simp <;> grind) (by simp <;> grind)
  zero_mul a := ext (by simp <;> grind) (by simp <;> grind)
  mul_zero a := ext (by simp <;> grind) (by simp <;> grind)
  ofNat_succ a := ext (Lean.Grind.Fin.ofNat_succ a) (Lean.Grind.Fin.ofNat_succ a)
  intCast_neg i := ext (Lean.Grind.Fin.intCast_neg i) (Lean.Grind.Fin.intCast_neg i)
  pow_zero a := rfl
  pow_succ a n := rfl
  mul_comm a b := ext (by simp <;> grind) (by simp <;> grind)
  neg_add_cancel a := ext (by simp <;> grind) (by simp <;> grind)
  sub_eq_add_neg a b := ext (by simp <;> grind) (by simp <;> grind)
  neg_zsmul i a := ext (by simp [HSMul.hSMul, SMul.smul]; grind) (by simp [HSMul.hSMul, SMul.smul]; grind)
end Cq

open ThetaLaws.Congruences.QuarticLines ThetaLaws.Congruences.QuarticLinesM

namespace Model

open Cq

/-- complex conjugation: swap the two coordinates -/
def conj (z : Cq) : Cq := ⟨z.v, z.u⟩

theorem conj_conj (z : Cq) : conj (conj z) = z := rfl
theorem conj_mul (a b : Cq) : conj (a * b) = conj a * conj b := rfl
theorem conj_one : conj (1 : Cq) = 1 := rfl

/-- `ζ = (77, 77⁻¹)`, `e^{2πi/64}` -/
def Zc : Cq := ⟨77, 333⟩

/-- `i = (ι, -ι)` -/
def Ic : Cq := ⟨487, 154⟩

theorem cpow_add (x : Cq) (a b : Nat) : cpow x (a + b) = cpow x a * cpow x b := by
  induction b with
  | zero => show cpow x a = cpow x a * cpow x 0; unfold cpow; apply Cq.ext <;> simp <;> grind
  | succ b ih => show cpow x (a + b) * x = cpow x a * (cpow x b * x); rw [ih]; grind

theorem Zc_64 : cpow Zc 64 = 1 := by decide +kernel

theorem cpow_64mul (d : Nat) : cpow Zc (64 * d) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.mul_succ, cpow_add, ih, Zc_64]; apply Cq.ext <;> simp <;> grind

theorem cpow_mod (n : Nat) : cpow Zc n = cpow Zc (n % 64) := by
  have h2 : cpow Zc n = cpow Zc (64 * (n / 64) + n % 64) := by congr 1; omega
  rw [h2, cpow_add, cpow_64mul]; apply Cq.ext <;> simp <;> grind

def ex (k : Int) : Cq := cpow Zc (k % 64).toNat

theorem ex_add (a b : Int) : ex (a + b) = ex a * ex b := by
  unfold ex
  have h : ((a + b) % 64).toNat = ((a % 64).toNat + (b % 64).toNat) % 64 := by omega
  rw [h, ← cpow_mod, cpow_add]

theorem Ic_sq : Ic * Ic = -1 := by decide +kernel

def phase : Phase4 Cq 16 where
  I := Ic
  ex := ex
  add := ex_add
  zero := by decide +kernel
  period := by decide +kernel
  quarter := by decide +kernel
  sq := Ic_sq


def wC : Cq := ⟨107, 127⟩
def sxC : Cq := ⟨117, 137⟩
def cC : Cq := ⟨13, 37⟩
def KC : Cq := ⟨166, 78⟩

/-- the Gauss sum `H(0) = Σ_{x mod 64} e^{2πi εe x²/64}`, `εe = -1` -/
def H0 : Cq := sumTo (fun x : Nat => phase.ex (-1 * inst5.s * x * x)) (16 * 4)

theorem H0_val : H0 = ⟨599, 58⟩ := by decide +kernel

theorem hBEW_model : H0 * H0 = 2 * phase.I * ((chi4 (-1 * inst5.s) : Int) : Cq) * ((16 * 4 : Nat) : Cq) := by
  rw [H0_val]; decide +kernel

theorem hcan_model : ∀ z : Cq, ((256 * ff inst5.x inst5.y * ff inst5.x inst5.y : Int) : Cq) * z = 0 → z = 0 := by
  have h : ((256 * ff inst5.x inst5.y * ff inst5.x inst5.y : Int) : Cq) = ⟨250, 250⟩ := by decide +kernel
  have h2 : ∀ a : Fin 641, (250 : Fin 641) * a = 0 → a = 0 := by decide +kernel
  rintro ⟨u, v⟩ hz
  rw [h] at hz
  have e1 : (250 : Fin 641) * u = 0 := congrArg Cq.u hz
  have e2 : (250 : Fin 641) * v = 0 := congrArg Cq.v hz
  rw [h2 u e1, h2 v e2]; rfl

/-- every hypothesis of `K_sq` holds at `n = 5`, `b = 7`; the conclusion is `K(w)²` there -/
theorem K_model : ((nn inst5.x inst5.y * nn inst5.x inst5.y : Int) : Cq) * (KC * KC) =
    phase.ex (-((4 * 4 : Nat) * inst5.b)) * ((sgn (inst5.m * ff inst5.x inst5.y / 4) : Int) : Cq)
      * (((gg inst5.x inst5.y : Int) : Cq) + ((ff inst5.x inst5.y : Int) : Cq) * phase.I) :=
  K_sq (R := Cq) inst5 (-1) 4 (by decide) (by decide) phase 1 13 0 1 (by decide) (by decide) wC sxC cC KC
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hBEW_model (by decide +kernel) hcan_model

/-! ## `Mw = -w̄` -/

theorem hcan400 : ∀ z : Cq, ((16 * nn inst5.x inst5.y * nn inst5.x inst5.y : Int) : Cq) * z = 0 → z = 0 := by
  have h : ((16 * nn inst5.x inst5.y * nn inst5.x inst5.y : Int) : Cq) = ⟨400, 400⟩ := by decide +kernel
  have h2 : ∀ a : Fin 641, (400 : Fin 641) * a = 0 → a = 0 := by decide +kernel
  rintro ⟨u, v⟩ hz
  rw [h] at hz
  rw [h2 u (congrArg Cq.u hz), h2 v (congrArg Cq.v hz)]; rfl

/-- `-w̄` satisfies the relation `16 (c w + a) Mw = 16 a w - (2be + mf)` that defines `Mw` -/
theorem mobius_sat :
    16 * (((16 * nn inst5.x inst5.y * nn inst5.x inst5.y * ff inst5.x inst5.y : Int) : Cq) * wC
        + ((nn inst5.x inst5.y * nn inst5.x inst5.y * inst5.s : Int) : Cq)) * (-(conj wC))
      = 16 * ((nn inst5.x inst5.y * nn inst5.x inst5.y * inst5.s : Int) : Cq) * wC
        - (((2 * inst5.b * inst5.s + inst5.m * ff inst5.x inst5.y : Int)) : Cq) := by decide +kernel

/-- and it is the only one: `mobius` at `n = 5`, `b = 7` -/
theorem mobius_model (Mw : Cq)
    (h : 16 * (((16 * nn inst5.x inst5.y * nn inst5.x inst5.y * ff inst5.x inst5.y : Int) : Cq) * wC
        + ((nn inst5.x inst5.y * nn inst5.x inst5.y * inst5.s : Int) : Cq)) * Mw
      = 16 * ((nn inst5.x inst5.y * nn inst5.x inst5.y * inst5.s : Int) : Cq) * wC
        - (((2 * inst5.b * inst5.s + inst5.m * ff inst5.x inst5.y : Int)) : Cq)) : Mw = -(conj wC) :=
  mobius inst5 phase.I wC (conj wC) Mw phase.sq (by decide +kernel) (by decide +kernel) h hcan400

/-! ## Corollary F′ and Theorem P′ with `S ≠ 0` -/

def d5 : PrimeD Cq := ⟨5, 1, 1 + 2 * Ic, 1 - 2 * Ic, ⟨84, 84⟩⟩

def ds5 : List (PrimeD Cq) := [d5]

theorem ds5_ok : ∀ d ∈ ds5, PrimeOk d conj := by
  intro d hd
  simp only [ds5, List.mem_singleton] at hd
  subst hd
  exact ⟨⟨by decide, by decide⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

def Gp5 : Cq := ⟨102, 421⟩
def Gb5 : Cq := -(conj Gp5)
def kap : Cq := KC * Gb5 * Ic
def s05 : Cq := 1 + conj kap

def ex2 : Cq := phase.ex (-((4 * 4 : Nat) * inst5.b)) * ((sgn (inst5.m * ff inst5.x inst5.y / 4) : Int) : Cq)
def xi : Cq := phase.ex (((4 * 4 : Nat) * inst5.b)) * ((sgn (inst5.m * ff inst5.x inst5.y / 4) : Int) : Cq)

theorem hcan25 : ∀ z : Cq, ((5 : Cq) * 5) * z = 0 → z = 0 := by
  have h2 : ∀ a : Fin 641, (25 : Fin 641) * a = 0 → a = 0 := by decide +kernel
  rintro ⟨u, v⟩ hz
  have h : ((5 : Cq) * 5) = ⟨25, 25⟩ := by decide +kernel
  rw [h] at hz
  rw [h2 u (congrArg Cq.u hz), h2 v (congrArg Cq.v hz)]; rfl

theorem s05_ne : s05 ≠ 0 := by decide +kernel

/-- Corollary F′ at `n = 5`, `a_5 = 1`, with `S ≠ 0`: every hypothesis holds -/
theorem corF_model : s05 * s05 * s05 * s05 * prodL QQ ds5 = xi * 1 * (s05 * conj s05 * (s05 * conj s05)) * prodL TT ds5 :=
  corF conj conj_mul conj_one ds5 ds5_ok 5 (prodL (fun d => d.pi) ds5) (prodL (fun d => d.pib) ds5) rfl rfl
    (by decide +kernel) hcan25 KC Gb5 Gp5 Ic (-1) 1 s05 (s05 * conj s05) ex2 xi
    (by unfold ex2; decide +kernel) (by unfold ex2 xi; decide +kernel) (by unfold s05 kap Gb5; decide +kernel) rfl
    (by decide +kernel) (by unfold Gb5; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

open Classical in
/-- `S_ψ(τ)` for the characters `φ0`, `φ̄0` at `w` and `-w̄`, 0 elsewhere -/
noncomputable def Sm (φ0 : Int → Cq) (ψ : Int → Cq) (τ : Cq) : Cq :=
  if τ = wC then (if ψ = φ0 then s05 else 0)
  else if τ = -(conj wC) then (if ψ = (fun k => conj (φ0 k)) then conj s05 else 0) else 0

theorem w_ne : -(conj wC) ≠ wC := by decide +kernel

/-- Theorem P′, first identity, with every hypothesis met and `S ≠ 0` -/
theorem thmP_model : conj (Sm (fun _ => Ic) (fun _ => Ic) wC) = KC * Gb5 * Ic * Sm (fun _ => Ic) (fun _ => Ic) wC := by
  have hconj : ∀ ψ : Int → Cq, Sm (fun _ => Ic) ψ (-(conj wC)) = conj (Sm (fun _ => Ic) (fun k => conj (ψ k)) wC) := by
    intro ψ
    unfold Sm
    rw [ite_eq_right w_ne.symm.symm, ite_eq_left rfl, ite_eq_left rfl]
    by_cases h : ψ = (fun k => conj ((fun _ => Ic) k))
    · have h' : (fun k => conj (ψ k)) = (fun _ => Ic) := by
        funext k; rw [h]; exact conj_conj Ic
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (fun k => conj (ψ k)) = (fun _ => Ic) := fun h2 => h (by
        funext k
        have h3 : conj (ψ k) = Ic := congrFun h2 k
        show ψ k = conj Ic
        rw [← h3]; exact (conj_conj (ψ k)).symm)
      rw [ite_eq_right h, ite_eq_right h']; rfl
  have hA : Sm (fun _ => Ic) (fun k => conj ((fun _ => Ic) k)) (-(conj wC)) = KC * Gb5 * Ic * Sm (fun _ => Ic) (fun _ => Ic) wC := by
    simp only [Sm, w_ne, ↓reduceIte]
    unfold s05 kap
    decide +kernel
  exact thmP conj conj_conj (Sm (fun _ => Ic)) (fun _ => Ic) wC (-(conj wC)) KC Gb5 Ic rfl hconj hA

theorem thmP_model_nonzero : Sm (fun _ => Ic) (fun _ => Ic) wC ≠ 0 := by
  unfold Sm; rw [ite_eq_left rfl, ite_eq_left rfl]; exact s05_ne

/-! ## Mutants -/

/-- `H(0)² = -2i(-4/εe) 64` fails -/
theorem mutant_BEW_sign : ¬ (H0 * H0 = -(2 * phase.I * ((chi4 (-1 * inst5.s) : Int) : Cq) * ((16 * 4 : Nat) : Cq))) := by
  rw [H0_val]; decide +kernel

/-- the sum without `ε` is not the Gauss sum with the stated square -/
theorem mutant_BEW_eps : ¬ (sumTo (fun x : Nat => phase.ex (inst5.s * x * x)) (16 * 4) *
    sumTo (fun x : Nat => phase.ex (inst5.s * x * x)) (16 * 4) =
    2 * phase.I * ((chi4 (-1 * inst5.s) : Int) : Cq) * ((16 * 4 : Nat) : Cq)) := by decide +kernel

/-- `K²` with `i^b` for `i^{-b}` fails -/
theorem mutant_Ksq_sign : ¬ (((nn inst5.x inst5.y * nn inst5.x inst5.y : Int) : Cq) * (KC * KC) =
    phase.ex (((4 * 4 : Nat) * inst5.b)) * ((sgn (inst5.m * ff inst5.x inst5.y / 4) : Int) : Cq)
      * (((gg inst5.x inst5.y : Int) : Cq) + ((ff inst5.x inst5.y : Int) : Cq) * phase.I)) := by decide +kernel

/-- at `n = 13` (`x = 3`, `y = 2`, `f = -12`) and `m` odd the sign `(-1)^{mf/4}` is `-1`, which is `(2/n)`; the factor
cannot be dropped -/
theorem mutant_sign_13 : sgn (ff 3 2 / 4) = -1 ∧ jac2 (nn 3 2) = -1 := by decide

/-- `G(φ)²` with `π̄_p` for `π_p` at `a_p = 1` fails -/
theorem mutant_G2 : ¬ (Gp5 * Gp5 = (-1) * 1 * prodL PP ds5) := by decide +kernel

/-- `conj` without the swap is not a model of `conj π_p = π̄_p` -/
theorem mutant_conj : ¬ ((fun z : Cq => z) d5.pi = d5.pib) := by decide +kernel

end Model

end ThetaLaws.Congruences.QuarticLinesModel

#print axioms ThetaLaws.Congruences.QuarticLinesModel.Model.K_model
#print axioms ThetaLaws.Congruences.QuarticLinesModel.Model.mobius_model
#print axioms ThetaLaws.Congruences.QuarticLinesModel.Model.corF_model
#print axioms ThetaLaws.Congruences.QuarticLinesModel.Model.thmP_model
#print axioms ThetaLaws.Congruences.QuarticLinesModel.Model.thmP_model_nonzero
