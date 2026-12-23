import ThetaLaws.Ternary.ThetaRatios
import ThetaLaws.Congruences.QuarticLinesM

/-!
# Hopkins's sum at class number 2: (243) and (245)

`docs/class-two.md`. Core Lean, no Mathlib.

**(245)**, `law245`: the case `h = 2` of `ThetaRatios.pair248`. With `X = A` the principal class (`a_A = 1`), `Y = [𝔑]`
and `Cl(D)` of exponent 2, `X Y [𝔑] = [𝔑]² = 1`, so `θ_Q(τ_B) = F conj θ_Q(τ_A)` with `|F|² Im τ_B = Im τ_A`, hence
`|θ_Q(τ_B)|² Im τ_B = |θ_Q(τ_A)|² Im τ_A`. The hypotheses are those of `pair248` and `[𝔑]² = 1`, `[𝔑] ≠ 1`; `Classes.gkz`
has no model, so `law245` is shown consistent only for what it adds: `Cl(D) = ℤ/2` (`z2`) and the final step on numbers.

**(243)**, Hecke's formula with a lattice for each class: `char_principal` shows that the quadratic character
`(β/𝔑)` at `β = a + cω` is `χ_{-N}(a) = (a/N)`, as `ω ∈ 𝔑`, from a Legendre symbol at each `p ∣ N` (`Leg` of
`QuarticLinesM`). `term_B` and `law243` do the bookkeeping of the page for the ideals `(β)𝔞⁻¹` of `B`: `φ(𝔟)φ(𝔞) = φ((β))`,
`N(𝔟)a_B = |β|²`, `φ(𝔞) conj φ(𝔞) = a_B`, so `φ(𝔞)·E_B = a_B·E_B'` with `E_B'` the sum of `φ((β))/|β|²` over `𝔞`; and with
Hecke's formula at each class (`hA`, `hB`: `Σ φ(𝔟)/N𝔟 = (π/√N) conj S_A` over the ideals of `A`, and the same over
the lattice `𝔞` with the phase `φ(𝔞)²/a_B²`), `L(φ, 1) = (π/√N)(conj S_A + (φ(𝔞)/a_B) conj S_B)` (cleared of `a_B`).

Not formalized: Hecke's formula for each lattice (Poisson summation, hypotheses `hA`, `hB`), that `φ(𝔞)² = (α/𝔑)α` has
modulus `a_B` (`hnorm` is the hypothesis; `norm_sq` proves the square), the sums over ideals (a linear functional `Ser`).
-/

namespace ThetaLaws.Ternary.ClassTwo

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast

open ThetaLaws.Ternary.ThetaRatios
open ThetaLaws.Ternary.ThetaRatios.Cx
open ThetaLaws.Congruences.QuarticLinesM

section Law245

variable {R : Type} [Field R] [IsCharP R 0] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [IsCharP R 0] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nsq_conj' (z : Cx R) : nsq (Cx.conj z) = nsq z := by simp [nsq, Cx.conj]; grind

/-- **(245).** At `h = 2` (`hh2`: `Cl(D)` has exponent 2), `A` principal with `a_A = 1`, `B = [𝔑]` not principal:
`|θ_Q(τ_B)|² Im τ_B = |θ_Q(τ_A)|² Im τ_A` -/
theorem law245 {n d : Int} {sd : R} (hsd : sd * sd = (d : R)) (hsd0 : 0 < sd) (hd : 0 < d) (hn : 0 < n)
    (T : Theta R n) (C : Classes R n d sd) {aY b b' c c' : Int} (haY : 0 < aY)
    (hc : b * b + d = 4 * (1 * n) * c) (hc' : b' * b' + d = 4 * (aY * n) * c') (hbb : (2 * n) ∣ (b - b'))
    {Nn : C.G} (hh2 : ∀ x : C.G, C.grp.mul x x = C.grp.one) (_hnp : Nn ≠ C.grp.one)
    (hA : C.cls ⟨1, b, n * c⟩ = C.grp.one) (hB : C.cls ⟨aY, b', n * c'⟩ = Nn) (hN : C.cls ⟨n, b, 1 * c⟩ = Nn)
    (pN : Prim ⟨n, b, 1 * c⟩) (pc : Prim ⟨1 * n, b, c⟩) (Q : Form) (hQ : T.IsQ Q) :
    nsq (T.θ Q (hp sd (aY * n) b')) * (hp sd (aY * n) b').im =
      nsq (T.θ Q (hp sd (1 * n) b)) * (hp sd (1 * n) b).im := by
  have hXY : C.grp.mul (C.grp.mul C.grp.one Nn) Nn = C.grp.one := by rw [C.grp.one_mul]; exact hh2 Nn
  obtain ⟨F, hF, hnF⟩ := pair248 hsd hsd0 hd hn T C (aX := 1) (aY := aY) (b := b) (b' := b') (c := c) (c' := c')
    (by omega) haY (by simp [Int.gcd]) hc hc' hbb hA hB hN hXY prim_one pN pc
  rw [hF Q hQ, nsq_mul, nsq_conj']
  have := hnF
  grind

end Law245

/-- `Cl(D) = ℤ/2`: the group of `hh2`, with `[𝔑] = true` not principal -/
def z2 : CGrp Bool where
  mul := fun x y => xor x y
  one := false
  inv := fun x => x
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  inv_mul := by decide

theorem z2_hh2 : ∀ x : Bool, z2.mul x x = z2.one := by decide
theorem z2_np : (true : Bool) ≠ z2.one := by decide

/-- `ℤ/3` for the mutant: `[𝔑]² ≠ 1`, so `X Y [𝔑] ≠ 1` and `pair248` does not apply -/
def z3 : CGrp (Fin 3) where
  mul := fun x y => x + y
  one := 0
  inv := fun x => -x
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  inv_mul := by decide

theorem mutant_z3 : ¬ (z3.mul (z3.mul z3.one 1) 1 = z3.one) := by decide

/-- the final step on numbers: `θ_B = F conj θ_A` and `|F|² Im τ_B = Im τ_A` give the modulus of (245) -/
theorem modulus_step {R : Type} [Field R] [IsCharP R 0] (nF nA iA iB : R) (h : nF * iB = iA) :
    nF * nA * iB = nA * iA := by grind

theorem modulus_model : (2 : Int) * 3 * 1 = 3 * 2 := by decide

/-- without `|F|² Im τ_B = Im τ_A` (here `2 · 1 ≠ 1`) the modulus fails -/
theorem mutant_modulus : ¬ ((2 : Int) * 3 * 1 = 3 * 1) := by decide

/-! ## (243) -/

section Law243

variable {R : Type} [CommRing R]

/-- a prime `p ∣ N` with its Legendre symbol and the residue of `β = a + cω` mod `𝔭`; `ω ∈ 𝔭` means `red (a, c) ≡ a` -/
structure PrimeAt where
  p : Int
  L : Leg p
  red : Int × Int → Int
  red_omega : ∀ a c, p ∣ red (a, c) - a

def prodI : List Int → Int
  | [] => 1
  | a :: l => a * prodI l

/-- `(β/𝔑) = ∏ (β/𝔭_i)` -/
def symN (ps : List PrimeAt) (β : Int × Int) : Int := prodI (ps.map fun q => q.L.sym (q.red β))

/-- `χ_{-N}(a) = (a/N) = ∏ (a/p_i)` -/
def jacN (ps : List PrimeAt) (a : Int) : Int := prodI (ps.map fun q => q.L.sym a)

/-- the character at `a + cω` is `χ_{-N}(a)`, as `ω ∈ 𝔑` -/
theorem char_principal (ps : List PrimeAt) (a c : Int) : symN ps (a, c) = jacN ps a := by
  unfold symN jacN
  congr 1
  apply List.map_congr_left
  intro q _
  exact q.L.cong _ _ (q.red_omega a c)

/-- `|φ(𝔞)|² = a_B` squared: from `φ(𝔞)² = (α/𝔑)α`, `(α/𝔑)² = 1` and `α conj α = a_B²` -/
theorem norm_sq (conj : R → R) (hmul : ∀ a b, conj (a * b) = conj a * conj b) (φa e α aB : R)
    (h1 : φa * φa = e * α) (hε : e * e = 1) (hce : conj e = e) (hα : α * conj α = aB * aB) :
    (φa * conj φa) * (φa * conj φa) = aB * aB := by
  have h2 : conj (φa * φa) = conj φa * conj φa := hmul _ _
  rw [h1, hmul, hce] at h2
  have : (φa * conj φa) * (φa * conj φa) = (φa * φa) * (conj φa * conj φa) := by grind
  rw [this, h1, ← h2]
  grind

/-- one ideal `𝔟 = (β)𝔞⁻¹` of `B`: `φ(𝔟)φ(𝔞) = φ((β))`, `N(𝔟) a_B = |β|²`, and the terms `t_𝔟 = φ(𝔟)/N𝔟`,
`t_β = φ((β))/|β|²` (as `t N = φ`) satisfy `φ(𝔞) t_𝔟 = a_B t_β` -/
theorem term_B (φa φb φβ aB Nb Nβ tb tβ : R) (hm : φb * φa = φβ) (hN : Nb * aB = Nβ) (htb : tb * Nb = φb)
    (htβ : tβ * Nβ = φβ) (hcan : ∀ z : R, Nb * z = 0 → z = 0) : φa * tb = aB * tβ := by
  have h : Nb * (φa * tb - aB * tβ) = 0 := by
    have e1 : Nb * (φa * tb) = φa * φb := by rw [← htb]; grind
    have e2 : Nb * (aB * tβ) = φβ := by rw [← htβ, ← hN]; grind
    rw [← hm] at e2
    grind
  have := hcan _ h
  grind

/-- **(243).** `L = E_A + E_B` (the ideals of `A` and of `B`); `E_B = Σ_𝔟 φ(𝔟)/N𝔟` and `E_B' = Σ_β φ((β))/|β|²` over the
lattice `𝔞`, with the termwise identities of `term_B` and `Ser` linear; `hA`, `hB` are Hecke's formula at each lattice
(`E_A = P conj S_A`, and `a_B² E_B' = φ(𝔞)² P conj S_B`); `P = π/√N`. Cleared of `a_B`:
`a_B L = P (a_B conj S_A + φ(𝔞) conj S_B)`, that is `L = P (conj S_A + (φ(𝔞)/a_B) conj S_B)`. -/
theorem law243 {ι : Type} (Ser : (ι → R) → R) (hlin : ∀ (c : R) (f g : ι → R), (∀ i, c * f i = g i) → c * Ser f = Ser g)
    (φa aB φa' P SAb SBb L EA : R) (φb φβ Nb Nβ tb tβ : ι → R)
    (hm : ∀ i, φb i * φa = φβ i) (hN : ∀ i, Nb i * aB = Nβ i) (htb : ∀ i, tb i * Nb i = φb i)
    (htβ : ∀ i, tβ i * Nβ i = φβ i) (hcanN : ∀ i z, Nb i * z = 0 → z = 0)
    (hnorm : φa * φa' = aB) (hcan : ∀ z : R, aB * z = 0 → z = 0)
    (hsplit : L = EA + Ser tb) (hA : EA = P * SAb)
    (hB : aB * aB * Ser tβ = φa * φa * P * SBb) :
    aB * L = P * (aB * SAb + φa * SBb) := by
  have h1 : φa * Ser tb = Ser fun i => aB * tβ i :=
    hlin φa tb _ fun i => term_B φa (φb i) (φβ i) aB (Nb i) (Nβ i) (tb i) (tβ i) (hm i) (hN i) (htb i) (htβ i) (hcanN i)
  have h2 : aB * Ser tβ = Ser fun i => aB * tβ i := hlin aB tβ _ fun i => rfl
  have h3 : φa * (aB * Ser tb - φa * P * SBb) = 0 := by
    have : φa * (aB * Ser tb) = aB * (φa * Ser tb) := by grind
    rw [h1, ← h2] at this
    grind
  have h4 : aB * (aB * Ser tb - φa * P * SBb) = 0 := by
    have : φa' * (φa * (aB * Ser tb - φa * P * SBb)) = 0 := by rw [h3]; grind
    grind
  have h5 := hcan _ h4
  rw [hsplit, hA]
  grind

end Law243

/-! ### The model for (243): `N = 3` -/

def sym3 (a : Int) : Int := if a % 3 = 1 then 1 else if a % 3 = 0 then 0 else -1

theorem sym3_mul (a b : Int) : sym3 (a * b) = sym3 a * sym3 b := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold sym3
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [Int.mul_emod, ha, hb]

def leg3 : Leg 3 where
  sym := sym3
  odd := by decide
  three := by decide
  prime a c h := by
    have h := Int.emod_eq_zero_of_dvd h
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    have : a % 3 = 0 ∨ c % 3 = 0 := by
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp_all [Int.mul_emod]
    rcases this with h | h
    · exact Or.inl (Int.dvd_of_emod_eq_zero h)
    · exact Or.inr (Int.dvd_of_emod_eq_zero h)
  mul := sym3_mul
  cong a b h := by
    unfold sym3
    have : a % 3 = b % 3 := by have := Int.emod_eq_zero_of_dvd h; omega
    rw [this]
  pm a h := by
    have h : a % 3 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
    have ha : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases ha with ha | ha <;> simp [sym3, ha]
  euler a := by
    show 3 ∣ sym3 a - a ^ ((Int.toNat 3 - 1) / 2)
    have hx : (Int.toNat 3 - 1) / 2 = 1 := rfl
    rw [hx, Int.pow_one]
    apply Int.dvd_of_emod_eq_zero
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    unfold sym3
    rcases ha with ha | ha | ha <;> simp [ha] <;> omega
  supp2 := by decide

/-- `D = -20`, `N = 3`, `ω = -1 + √-5 ∈ 𝔭 = (3, √-5 - 1)`; `red (a, c) = a + 3c` -/
def ps3 : List PrimeAt := [⟨3, leg3, fun β => β.1 + 3 * β.2, fun a c => ⟨c, by simp only; grind⟩⟩]

/-- `(β/𝔑) = (a/3)` at `β = a + cω`, here `-2 + 5ω`: the character at `a + cω` does not depend on `c` -/
theorem char_model : symN ps3 (-2, 5) = jacN ps3 (-2) ∧ symN ps3 (-2, 5) = 1 := ⟨char_principal ps3 (-2) 5, by decide⟩

/-- the model of `law243` over `ℤ`: `a_B = 4`, `φ(𝔞) = 2`, one ideal of `B`, `E_A = 3`, `E_B = 2`, `E_B' = 1`, `L = 5` -/
theorem model243 : (4 : Int) * 5 = 1 * (4 * 3 + 2 * 4) :=
  law243 (R := Int) (ι := Unit) (fun f => f ()) (fun c f g h => h ()) 2 4 2 1 3 4 5 3
    (fun _ => 4) (fun _ => 8) (fun _ => 2) (fun _ => 8) (fun _ => 2) (fun _ => 1)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ z h => by omega) (by decide) (fun z h => by omega) (by decide) (by decide) (by decide)

/-- the page's control `-φ(𝔞)/a_B` fails at the model: `20 ≠ 1 · (4·3 - 2·4)` -/
theorem mutant_sign : ¬ ((4 : Int) * 5 = 1 * (4 * 3 + (-2) * 4)) := by decide

/-- `1/a_B` in place of `φ(𝔞)/a_B` fails -/
theorem mutant_factor : ¬ ((4 : Int) * 5 = 1 * (4 * 3 + 1 * 4)) := by decide

/-- a symbol that is not constant on residues, `(β/𝔭)` taken at `c`: `red (a, c) = c` is not `≡ a` -/
theorem mutant_red : ¬ (3 ∣ (fun (β : Int × Int) => β.2) (1, 2) - 1) := by decide

end ThetaLaws.Ternary.ClassTwo

#print axioms ThetaLaws.Ternary.ClassTwo.law245
#print axioms ThetaLaws.Ternary.ClassTwo.char_principal
#print axioms ThetaLaws.Ternary.ClassTwo.norm_sq
#print axioms ThetaLaws.Ternary.ClassTwo.term_B
#print axioms ThetaLaws.Ternary.ClassTwo.law243
#print axioms ThetaLaws.Ternary.ClassTwo.model243
#print axioms ThetaLaws.Ternary.ClassTwo.char_model
