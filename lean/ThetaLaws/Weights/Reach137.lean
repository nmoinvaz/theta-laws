import ThetaLaws.TwoAdic.Laws11
import ThetaLaws.Weights.TwoAdic

/-!
# Each floor of (137) is reached

`proofs/weights-2-adic.md`, Proposition R. In each of the 32 classes of a unit `u` and a parity of `k₃` there is
a prime `𝔫 = (λ)` with `ρ = 0` and `m = 0`. `wits` lists one per class, the least, from `reach.py`, and
`wits_check` verifies each by computation: `p` prime, `≡ 1 (mod 4)` at `k₃` even and `≡ 3` at `k₃` odd; `N(λ) = p`
with `λ` a square mod `√−7`; the bits `a, b, a', b'` of `λ` read in `ℤ₂` at both places over 2; kernels of order 2
for Lemma 11's matrices of `Sel_z₇` and `Sel_z̄₇`; `D = uwλ` a square at each place over 2 where `ε_u` is
unramified; and `f_u = 1 + e - g`. `wits_cover` finds one in every class.

`reach` turns a witness into the claim, given the cited theorems as hypotheses (`AtWit`). Lemma 11's matrices give
`dim Sel₂ = 2`, so `ρ = 0`, and the floor law of (123) gives `L ≠ 0` and `δ₀(u) = 0`. At a good place `E_D` is
the twist of `E` by an unramified extension in which `D` is a square, so `N_𝔮 = #Ẽ(𝔽₂) = 2` and `m = 0`. Lemma 3
then puts `Y₀(u)` exactly at `2^{k+e}`, and `reach_step`, from Theorem 1 at `(0, j)`, puts `Y_j(u_j)` there too,
which by Lemma 3 is `δ_j(u_j) = 0`. As `u ↦ (−1)^j u` permutes the units, every `F_j` is reached in every class.
-/

namespace ThetaLaws.Weights.Reach137

open Lean.Grind ThetaLaws.Weights
open ThetaLaws.Weights.TwoAdic (HidaTilouineTwistIE theorem1 rootZ7 M2 v2f unram unitAt gOf eOf fUTable zmul
  znorm)
open ThetaLaws.TwoAdic (Bits7 selmer7 kerN vec7 unitData7 Twist Cited at_floor_iff pow2_inj)

/-! ## Theorem 1 at an exact level -/

/-- where the twist bound `c` is at least 1, an exact level `|S|` of `Y` passes to `Yt` -/
theorem reach_step {α Λ : Type} [CommRing α] (H : HidaTilouineTwistIE α Λ) (l : Λ) (hc : 1 ≤ H.c)
    (h : ¬ Dv (2 : α) (H.size l + 1) (H.Y l)) :
    Dv (2 : α) (H.size l) (H.Yt l) ∧ ¬ Dv (2 : α) (H.size l + 1) (H.Yt l) := by
  have ⟨hf, hag⟩ := theorem1 H l
  exact ⟨(hag _ (by omega)).mpr hf, fun h' => h ((hag _ (by omega)).mp h')⟩

/-! ## The witnesses -/

/-- a witness: the unit's name in `unit7`, its exponents of `(−1, z₇, z̄₇, √−7)`, `k₃` odd, `p`, and
`λ = a + b z₇` -/
structure Wit where
  u : String
  ex : Nat × Nat × Nat × Nat
  k3odd : Bool
  p : Nat
  lam : Int × Int
  deriving Repr

/-- **Data**, the 32 witnesses of `reach.py` -/
def wits : List Wit := [
  ⟨"1", (0, 0, 0, 0), false, 137, (-1, -8)⟩, ⟨"1", (0, 0, 0, 0), true, 71, (7, 2)⟩,
  ⟨"z̄₇", (0, 0, 1, 0), false, 53, (-7, 4)⟩, ⟨"z̄₇", (0, 0, 1, 0), true, 11, (1, 2)⟩,
  ⟨"z̄₇√−7", (0, 0, 1, 1), false, 37, (-1, -4)⟩, ⟨"z̄₇√−7", (0, 0, 1, 1), true, 11, (1, 2)⟩,
  ⟨"z₇", (0, 1, 0, 0), false, 113, (5, -8)⟩, ⟨"z₇", (0, 1, 0, 0), true, 23, (3, 2)⟩,
  ⟨"2", (0, 1, 1, 0), false, 53, (-7, 4)⟩, ⟨"2", (0, 1, 1, 0), true, 11, (1, 2)⟩,
  ⟨"2√−7", (0, 1, 1, 1), false, 29, (3, -4)⟩, ⟨"2√−7", (0, 1, 1, 1), true, 11, (1, 2)⟩,
  ⟨"z₇√−7", (0, 1, 0, 1), false, 29, (3, -4)⟩, ⟨"z₇√−7", (0, 1, 0, 1), true, 11, (1, 2)⟩,
  ⟨"−1", (1, 0, 0, 0), false, 29, (3, -4)⟩, ⟨"−1", (1, 0, 0, 0), true, 11, (1, 2)⟩,
  ⟨"−z̄₇", (1, 0, 1, 0), false, 29, (3, -4)⟩, ⟨"−z̄₇", (1, 0, 1, 0), true, 43, (-5, -2)⟩,
  ⟨"−z̄₇√−7", (1, 0, 1, 1), false, 37, (-1, -4)⟩, ⟨"−z̄₇√−7", (1, 0, 1, 1), true, 11, (1, 2)⟩,
  ⟨"−z₇", (1, 1, 0, 0), false, 37, (-1, -4)⟩, ⟨"−z₇", (1, 1, 0, 0), true, 11, (1, 2)⟩,
  ⟨"−2", (1, 1, 1, 0), false, 113, (5, -8)⟩, ⟨"−2", (1, 1, 1, 0), true, 23, (3, 2)⟩,
  ⟨"−2√−7", (1, 1, 1, 1), false, 29, (3, -4)⟩, ⟨"−2√−7", (1, 1, 1, 1), true, 11, (1, 2)⟩,
  ⟨"−z₇√−7", (1, 1, 0, 1), false, 29, (3, -4)⟩, ⟨"−z₇√−7", (1, 1, 0, 1), true, 43, (-5, -2)⟩,
  ⟨"−√−7", (1, 0, 0, 1), false, 113, (5, -8)⟩, ⟨"−√−7", (1, 0, 0, 1), true, 43, (-5, -2)⟩,
  ⟨"√−7", (0, 0, 0, 1), false, 113, (5, -8)⟩, ⟨"√−7", (0, 0, 0, 1), true, 11, (1, 2)⟩]

/-- trial division -/
def prime (p : Nat) : Bool := 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

/-- `x = a + b z₇` read in `ℤ₂` at the place `z₇` (`val = 1`) or `z̄₇` (`val = 0`), mod `2^10` -/
def atPl (val : Nat) (x : Int × Int) : Nat :=
  let z : Int := if val = 1 then (rootZ7 : Int) else 1 - (rootZ7 : Int)
  ((x.1 + x.2 * z) % (M2 : Int)).toNat

/-- `[λ ≡ −1 (mod 4)]` and `[λ ≡ ±3 (mod 8)]` at a place -/
def bitsAt (val : Nat) (x : Int × Int) : List Nat :=
  let n := atPl val x % 8
  [if n % 4 = 3 then 1 else 0, if n = 3 ∨ n = 5 then 1 else 0]

/-- `a, b` at `z₇`, then `a', b'` at `z̄₇` -/
def bitsOf (x : Int × Int) : List Nat := bitsAt 1 x ++ bitsAt 0 x

/-- one prime with these bits; at `k = 1` there are no symbols `c_ij` -/
def beta (bs : List Nat) : Bits7 :=
  { k := 1, e := fun j i => i == 0 && bs.getD j 0 == 1, c := fun _ _ => false,
    recip := fun i j _ _ hij => absurd (by omega : i = j) hij }

/-- `|Sel_z₇|` (`iso = 0`) or `|Sel_z̄₇|` (`iso = 1`): the kernel of Lemma 11's matrix at `t = a` -/
def selK (w : Wit) (iso : Nat) : Nat :=
  let β := beta (bitsOf w.lam)
  let F := selmer7 w.u w.k3odd "a0" β.sums iso
  kerN F (β.real (vec7 "a0") F.s)

/-- the unit with these exponents of `−1, z₇, z̄₇, √−7` -/
def unitOf (ex : Nat × Nat × Nat × Nat) : Int × Int :=
  let gens : List ((Int × Int) × Nat) := [((-1, 0), ex.1), ((0, 1), ex.2.1), ((1, -1), ex.2.2.1), ((-1, 2), ex.2.2.2)]
  gens.foldl (fun acc g => if g.2 = 1 then zmul acc g.1 else acc) (1, 0)

/-- `w = ±1` at `k₃` even and `±√−7` at `k₃` odd, with `wλ ≡ 1 (mod 4)` at `z₇` -/
def twW (k3odd : Bool) (lam : Int × Int) : Int × Int :=
  let w0 : Int × Int := if k3odd then (-1, 2) else (1, 0)
  if atPl 1 (zmul w0 lam) % 4 = 1 then w0 else (-w0.1, -w0.2)

/-- `D = u w λ` -/
def dOf (w : Wit) : Int × Int := zmul (unitOf w.ex) (zmul (twW w.k3odd w.lam) w.lam)

/-- a square of `ℚ₂*`: even valuation and unit part `≡ 1 (mod 8)` -/
def sq2 (n : Nat) : Bool := let a := v2f 10 n; a % 2 == 0 && (n / 2 ^ a) % 8 == 1

/-- `ε_u` unramified at the place: the good primes over 2 of (137) -/
def good (w : Wit) (val : Nat) : Bool := unram (unitAt val w.ex)

/-- `f_u` of the table of (123) -/
def fU (w : Wit) : Int :=
  ((fUTable.find? (·.1 == w.ex)).map fun x => if w.k3odd then x.2.2 else x.2.1).getD 0

/-- `k₃` odd as `0, 1` -/
def k3n (w : Wit) : Nat := if w.k3odd then 1 else 0

/-- `#Ẽ(𝔽₂)` for 49a1, `y² + xy = x³ − x² − 2x − 1`: the affine points and the point at infinity -/
def pointsE : Nat :=
  1 + (([0, 1] : List Int).flatMap fun x => ([0, 1] : List Int).filter fun y =>
    (y * y + x * y - x * x * x + x * x + 2 * x + 1) % 2 == 0).length

theorem pointsE_eq : pointsE = 2 := by decide

/-- the good places, as `val ∈ [1, 0]` -/
def goods (w : Wit) : List Nat := ([1, 0] : List Nat).filter (good w)

/-- the checks of one witness -/
def check (w : Wit) : Bool :=
  prime w.p && w.p % 4 == (if w.k3odd then 3 else 1) && znorm w.lam == (w.p : Int) &&
  [1, 2, 4].contains ((w.lam.1 + 4 * w.lam.2) % 7).toNat &&
  (unitData7 w.u).1 == [w.ex.1, w.ex.2.1, w.ex.2.2.1, w.ex.2.2.2] &&
  selK w 0 == 2 && selK w 1 == 2 &&
  (goods w).all (fun val => unram (atPl val (dOf w)) && sq2 (atPl val (dOf w))) &&
  fU w == 1 + eOf w.ex (k3n w) - gOf w.ex

theorem wits_check : wits.all check = true := by decide +kernel

/-- the 32 classes: the 16 units of the table of (123), at both parities -/
def classes : List ((Nat × Nat × Nat × Nat) × Bool) := fUTable.flatMap fun x => [(x.1, false), (x.1, true)]

theorem wits_cover : classes.length = 32 ∧
    classes.all (fun c => wits.any fun w => w.ex == c.1 && w.k3odd == c.2) = true := by decide

/-! ## From a witness to the claim -/

/-- `m`, the good places with `N_𝔮 = 4` -/
def mOf (N : Nat → Int) (w : Wit) : Nat := (goods w).countP fun val => N val == 4

/-- The cited inputs at one witness, `k = 1`. -/
structure AtWit (w : Wit) (α Λ : Type) [CommRing α] where
  /-- `dim Sel_z₇` (`iso = 0`) and `dim Sel_z̄₇` (`iso = 1`) -/
  sel : Nat → Nat
  /-- `dim Sel₂(E_D/K)` -/
  selDim : Nat
  /-- **`𝒪`-modules**, as `Lemma11Setting.split`: `Sel₂ = Sel_z₇ ⊕ Sel_z̄₇` -/
  split : selDim = sel 0 + sel 1
  /-- **Schaefer and reciprocity**: the matrix of local conditions in the proof of Lemma 11 of `two-adic.md`,
  whose construction does not use the line, so holds at every unit -/
  schaefer : ∀ iso, iso < 2 → 2 ^ sel iso = selK w iso
  /-- the twist `E_D` at weight 2 -/
  x : Twist
  /-- **Lemma 3** of `two-adic.md`: `dim Sel₂ = 2 + 2ρ` -/
  lemma3 : selDim = 2 + 2 * x.rho
  /-- the cited theorems of (123), with the floor `k + f_u` -/
  cited : Cited x (1 + fU w)
  /-- `N_𝔮 = #Ẽ_D(𝔽_𝔮)` at the places over 2 -/
  N : Nat → Int
  /-- **Quadratic twist**: at a good place `E_D` is the twist of `E` by the unramified `K_𝔮(√D)`, so
  `a_𝔮(E_D) = a_𝔮(E)` where `D` is a square and `−a_𝔮(E)` where not, with `a_𝔮(E) = 3 − #Ẽ(𝔽₂)` -/
  twist : ∀ val, good w val = true →
    N val = 3 - (if sq2 (atPl val (dOf w)) then 1 else -1) * (3 - (pointsE : Int))
  /-- `Y₀(u)`, the integral of `λ_{u,0}` against the measure -/
  Y0 : α
  /-- **Lemma 3** of `weights-2-adic.md` at `j = 0`, where `L ≠ 0`: `v(Y₀) = v(X₀) − 1 + g + m` -/
  vY0 : ¬ x.Lzero → ∀ n : Nat, Dv (2 : α) n Y0 ↔ (n : Int) ≤ x.v2V - 1 + gOf w.ex + mOf N w
  /-- **Hida–Tilouine** at `(0, j)`, as in `theorem1`: `Y = Y₀(u)`, `Yt = Y_j(u_j)` -/
  H : Nat → HidaTilouineTwistIE α Λ
  l : Nat → Λ
  hY : ∀ j, (H j).Y (l j) = Y0
  /-- `|S| = k + e` -/
  hS : ∀ j, ((H j).size (l j) : Int) = 1 + eOf w.ex (k3n w)
  /-- `c = v₂(j) + 1 ≥ 1` -/
  hc : ∀ j, 1 ≤ j → 1 ≤ (H j).c

/-- **Proposition R** at one witness: `ρ = 0`, `L ≠ 0`, `δ₀(u) = 0`, `m = 0`, and for every `j ≥ 1`
`Y_j(u_j)` is exactly at `2^{k+e}`, which is `δ_j(u_j) = 0` by Lemma 3 (`delta_eq`). -/
theorem reach {w : Wit} (hw : w ∈ wits) {α Λ : Type} [CommRing α] (A : AtWit w α Λ) :
    A.x.rho = 0 ∧ ¬ A.x.Lzero ∧ A.x.v2V = 1 + fU w ∧ mOf A.N w = 0 ∧
    ∀ j, 1 ≤ j → Dv (2 : α) ((A.H j).size (A.l j)) ((A.H j).Yt (A.l j)) ∧
      ¬ Dv (2 : α) ((A.H j).size (A.l j) + 1) ((A.H j).Yt (A.l j)) := by
  have hck := List.all_eq_true.mp wits_check w hw
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hs0⟩, hs1⟩, hsq⟩, hf⟩ := hck
  -- `ρ = 0`
  have e0 := A.schaefer 0 (by decide)
  have e1 := A.schaefer 1 (by decide)
  rw [hs0, show (2 : Nat) = 2 ^ 1 from rfl] at e0
  rw [hs1, show (2 : Nat) = 2 ^ 1 from rfl] at e1
  have h0 := pow2_inj e0
  have h1 := pow2_inj e1
  have hrho : A.x.rho = 0 := by have := A.split; have := A.lemma3; omega
  have ⟨hnz, hv⟩ := (at_floor_iff A.cited).1.mpr hrho
  -- `m = 0`
  have hm : mOf A.N w = 0 := by
    unfold mOf
    rw [List.countP_eq_zero]
    intro val hval
    have hg : good w val = true := (List.mem_filter.mp hval).2
    have hd := hsq val hval
    have hN := A.twist val hg
    rw [hd.2, pointsE_eq] at hN
    simp [hN]
  -- `Y₀(u)` exactly at `2^{k+e}`
  have hY := A.vY0 hnz
  refine ⟨hrho, hnz, hv, hm, fun j hj => ?_⟩
  have hsz := A.hS j
  have hnot : ¬ Dv (2 : α) ((A.H j).size (A.l j) + 1) ((A.H j).Y (A.l j)) := by
    rw [A.hY j, hY, hm, hv, hf]
    omega
  exact reach_step (A.H j) (A.l j) (A.hc j hj) hnot

end ThetaLaws.Weights.Reach137
