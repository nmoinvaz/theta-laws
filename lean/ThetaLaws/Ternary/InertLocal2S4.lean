/-!
# The local term at 2 of (256), (259), (262): the cocycle `R_Γ` on `S₄`

`inert-local2.md`, Step 5(e). `Γ = V ⋊ GL₂(𝔽₂)`, `V = 𝔽₂²`, is `S₄` (24 elements `(v, A)`, product
`(v, A)(v', A') = (v + A v', A A')`). With `sgn(A) = 1` exactly when `A` has order 2, `q(v) = [v ≠ 0]`, `e` the Weil
pairing `e(x, y) = x₀y₁ + x₁y₀` and `Ω` an element of order 3 of `GL₂(𝔽₂)`,

`R_Γ((v, A), (v', A')) = sgn(A) q(v') + e((1 + Ω) v, A v')`.

For both elements `Ω` of order 3 (`omegas_eq`), `R_cocycle` proves that `R_Γ` is a 2-cocycle, `R_not_coboundary` that it is
not a coboundary, and `R_sgn_not_coboundary` that `R_Γ + sgn ∪ sgn` is not one either. A coboundary is
`(g, h) ↦ f g + f h + f (gh)` for some `f`; the proof that there is none is a certificate (`not_cob_of_cert`): two
commuting elements `a, b` with `r(a, b) + r(b, a) = 1`, since `(a, b) + (b, a)` is a 2-cycle that pairs to 0 with
every coboundary. The `mutant_*` theorems show that `sgn ∪ q∘ξ` alone, `c* ∪ ξ` alone and `c* = ξ` in place of
`(1 + Ω) ξ` are no cocycles, and `control_cert` that the certificate is not found for a coboundary. `Γ` is a group on its
24 elements (`mul_assoc_elems`, `mul_closed`, `inv_exists`).

The local terms at `d` and at the real place are in `InertLocal2Words.lean`.
-/

namespace ThetaLaws.Ternary.InertLocal2S4

/-- `(v, A)` with `v = (v0, v1)` and `A = ((a, b), (c, d))` over `𝔽₂` -/
structure G where
  v0 : Bool
  v1 : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq

def mulG (g h : G) : G where
  v0 := g.v0 ^^ ((g.a && h.v0) ^^ (g.b && h.v1))
  v1 := g.v1 ^^ ((g.c && h.v0) ^^ (g.d && h.v1))
  a := (g.a && h.a) ^^ (g.b && h.c)
  b := (g.a && h.b) ^^ (g.b && h.d)
  c := (g.c && h.a) ^^ (g.d && h.c)
  d := (g.c && h.b) ^^ (g.d && h.d)

def one : G := ⟨false, false, true, false, false, true⟩

/-- the matrix part of `g`, as an element with `v = 0` -/
def mat (g : G) : G := ⟨false, false, g.a, g.b, g.c, g.d⟩

def det (g : G) : Bool := (g.a && g.d) ^^ (g.b && g.c)

def ofCode (n : Nat) : G :=
  ⟨n % 2 == 1, n / 2 % 2 == 1, n / 4 % 2 == 1, n / 8 % 2 == 1, n / 16 % 2 == 1, n / 32 % 2 == 1⟩

/-- the 24 elements of `Γ` -/
def elems : List G := ((List.range 64).map ofCode).filter det

def pw (g : G) : Nat → G
  | 0 => one
  | n + 1 => mulG (pw g n) g

def isId (g : G) : Bool := g.a && !g.b && !g.c && g.d

def sgn (g : G) : Bool := !isId (mat g) && isId (mulG (mat g) (mat g))

def order3 (g : G) : Bool := !isId (mat g) && isId (pw (mat g) 3)

def q (g : G) : Bool := g.v0 || g.v1

/-- the Weil pairing of the vectors `(x0, x1)` and `(y0, y1)` -/
def e (x0 x1 y0 y1 : Bool) : Bool := (x0 && y1) ^^ (x1 && y0)

/-- `sgn(A) q(v')` -/
def rpsi (g h : G) : Bool := sgn g && q h

/-- `e(m v, A v')` for the matrix `m`, here `m = 1 + Ω` or, in the mutant, `m = 1` -/
def rcs (m g h : G) : Bool :=
  e ((m.a && g.v0) ^^ (m.b && g.v1)) ((m.c && g.v0) ^^ (m.d && g.v1))
    ((g.a && h.v0) ^^ (g.b && h.v1)) ((g.c && h.v0) ^^ (g.d && h.v1))

/-- `1 + Ω` -/
def onePlus (om : G) : G := ⟨false, false, !om.a, om.b, om.c, !om.d⟩

/-- the cocycle `R_Γ` for `Ω = om` -/
def R (om g h : G) : Bool := rpsi g h ^^ rcs (onePlus om) g h

def sgnCup (g h : G) : Bool := sgn g && sgn h

/-- the elements `Ω` of order 3 -/
def omegas : List G := elems.filter fun g => !g.v0 && !g.v1 && order3 g

def om1 : G := ⟨false, false, false, true, true, true⟩
def om2 : G := ⟨false, false, true, true, true, false⟩

/-! ## `Γ` is a group on `elems` -/

theorem elems_length : elems.length = 24 := by decide +kernel

theorem mul_closed : elems.all (fun g => elems.all fun h => elems.contains (mulG g h)) = true := by decide +kernel

theorem mul_assoc_elems :
    elems.all (fun g => elems.all fun h => elems.all fun k => mulG (mulG g h) k == mulG g (mulG h k)) = true := by
  decide +kernel

theorem one_mem : elems.contains one = true := by decide +kernel

theorem one_mul_elems : elems.all (fun g => mulG one g == g && mulG g one == g) = true := by decide +kernel

theorem inv_exists : elems.all (fun g => elems.any fun h => mulG g h == one && mulG h g == one) = true := by
  decide +kernel

theorem omegas_eq : omegas = [om2, om1] := by decide +kernel

/-! ## Cocycles and coboundaries -/

def IsCocycle (r : G → G → Bool) : Prop :=
  ∀ g ∈ elems, ∀ h ∈ elems, ∀ k ∈ elems, (r h k ^^ r (mulG g h) k ^^ r g (mulG h k) ^^ r g h) = false

def IsCob (r : G → G → Bool) : Prop :=
  ∃ f : G → Bool, ∀ g ∈ elems, ∀ h ∈ elems, r g h = (f g ^^ f h ^^ f (mulG g h))

def cocBool (r : G → G → Bool) : Bool :=
  elems.all fun g => elems.all fun h => elems.all fun k => !(r h k ^^ r (mulG g h) k ^^ r g (mulG h k) ^^ r g h)

theorem cocBool_iff (r : G → G → Bool) : cocBool r = true ↔ IsCocycle r := by
  simp only [cocBool, IsCocycle, List.all_eq_true, Bool.not_eq_true']

/-- two commuting elements `a, b` with `r(a, b) + r(b, a) = 1` -/
def cert (r : G → G → Bool) : Bool :=
  elems.any fun a => elems.any fun b => mulG a b == mulG b a && (r a b ^^ r b a)

theorem not_cob_of_cert {r : G → G → Bool} (h : cert r = true) : ¬ IsCob r := by
  simp only [cert, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨a, ha, b, hb, hab, hr⟩ := h
  rintro ⟨f, hf⟩
  have h1 := hf a ha b hb
  have h2 := hf b hb a ha
  rw [hab] at h1
  rw [h1, h2] at hr
  revert hr
  cases f a <;> cases f b <;> cases f (mulG b a) <;> decide

theorem not_cocycle_of_bool {r : G → G → Bool} (h : cocBool r = false) : ¬ IsCocycle r := fun hc => by
  rw [← cocBool_iff] at hc
  rw [hc] at h
  exact Bool.noConfusion h

/-! ## `R_Γ` at both elements of order 3 -/

theorem R_cocycle_1 : IsCocycle (R om1) := (cocBool_iff _).mp (by decide +kernel)
theorem R_cocycle_2 : IsCocycle (R om2) := (cocBool_iff _).mp (by decide +kernel)

theorem R_cert_1 : cert (R om1) = true := by decide +kernel
theorem R_cert_2 : cert (R om2) = true := by decide +kernel

theorem R_sgn_cert_1 : cert (fun g h => R om1 g h ^^ sgnCup g h) = true := by decide +kernel
theorem R_sgn_cert_2 : cert (fun g h => R om2 g h ^^ sgnCup g h) = true := by decide +kernel

/-- for both `Ω` of order 3: `R_Γ` is a 2-cocycle -/
theorem R_cocycle : ∀ om ∈ omegas, IsCocycle (R om) := by
  rw [omegas_eq]
  intro om hom
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hom
  rcases hom with rfl | rfl
  · exact R_cocycle_2
  · exact R_cocycle_1

/-- for both `Ω` of order 3: `R_Γ` is not a coboundary -/
theorem R_not_coboundary : ∀ om ∈ omegas, ¬ IsCob (R om) := by
  rw [omegas_eq]
  intro om hom
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hom
  rcases hom with rfl | rfl
  · exact not_cob_of_cert R_cert_2
  · exact not_cob_of_cert R_cert_1

/-- for both `Ω` of order 3: `R_Γ + sgn ∪ sgn` is not a coboundary -/
theorem R_sgn_not_coboundary : ∀ om ∈ omegas, ¬ IsCob (fun g h => R om g h ^^ sgnCup g h) := by
  rw [omegas_eq]
  intro om hom
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hom
  rcases hom with rfl | rfl
  · exact not_cob_of_cert R_sgn_cert_2
  · exact not_cob_of_cert R_sgn_cert_1

/-! ## Mutants -/

theorem mutant_rpsi : ¬ IsCocycle rpsi := not_cocycle_of_bool (by decide +kernel)

theorem mutant_rcs_1 : ¬ IsCocycle (rcs (onePlus om1)) := not_cocycle_of_bool (by decide +kernel)
theorem mutant_rcs_2 : ¬ IsCocycle (rcs (onePlus om2)) := not_cocycle_of_bool (by decide +kernel)

/-- `c* = ξ` in place of `(1 + Ω) ξ` -/
theorem mutant_cstar : ¬ IsCocycle (fun g h => rpsi g h ^^ rcs one g h) := not_cocycle_of_bool (by decide +kernel)

/-- a coboundary: no certificate, so the certificate test is not vacuous -/
theorem control_cert : cert (fun g h => g.v0 ^^ h.v0 ^^ (mulG g h).v0) = false := by decide +kernel

theorem control_sgn_hom : cert (fun g h => sgn g ^^ sgn h ^^ sgn (mulG g h)) = false := by decide +kernel

end ThetaLaws.Ternary.InertLocal2S4

#print axioms ThetaLaws.Ternary.InertLocal2S4.R_cocycle
#print axioms ThetaLaws.Ternary.InertLocal2S4.R_not_coboundary
#print axioms ThetaLaws.Ternary.InertLocal2S4.R_sgn_not_coboundary
#print axioms ThetaLaws.Ternary.InertLocal2S4.mutant_cstar
