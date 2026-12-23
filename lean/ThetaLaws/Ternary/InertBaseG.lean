/-!
# Lemma G of `inert-base.md`, for every group

`proofs/inert-base.md`, Step 1 (Lemma G), with the conventions of Step 0 and of Step 5 of `inert-255.md`. A group `G`
(`Grp`: associativity, left identity, left inverse) acts on `{0, 1, 2}` (`Act`: `act g (act h i) = act (g h) i`), so on
`V = 𝔽₂³` (`Fin 3 → Bool`) by `(g v)_j = v_{g⁻¹ j}`; `e` is the dot product, and `e (g x) (g y) = e x y`
(`e_gact`). `ψ : G → 𝔽₂` is a homomorphism. Cochains are inhomogeneous, `d` is
`(dv)(g) = g v + v`, `(dc)(g, h) = c(g) + g c(h) + c(g h)` for a `V`-valued 1-cochain and
`(dμ)(g, h) = μ(g) + μ(h) + μ(g h)` for an 𝔽₂-valued one. The cups go through `e`:
`(a ∪ b)(g, h) = e(a(g), g b(h))` for two 1-cochains, `(ξ ∪ v')(g) = e(ξ(g), g v')`, `(v ∪ ξ')(g) = e(v, ξ'(g))`,
`(A ∪ v')(g, h) = e(A(g, h), g h v')` for a 2-cochain, `(ψ ∪ ξ)(g, h) = ψ(g) g ξ(h)` and
`(ψ ∪ μ)(g, h) = ψ(g) μ(h)`, with `κ(g) = ψ(g) g v`.

Proved for every `G`: the five identities of the `algebra` step of `laws/inert_base.py` (`dκ = ψ ∪ dv`,
`κ ∪ ξ' = ψ ∪ (v ∪ ξ')`, `ψ ∪ (ξ ∪ v') = (ψ ∪ ξ) ∪ v'`, `ψ ∪ (v ∪ dv') = (ψ ∪ dv) ∪ v'`,
`d(c ∪ v') = dc ∪ v' + c ∪ dv'`), and `lemmaG`: `M̃ - M = d(c ∪ v' + κ ∪ v')` from
`M̃ - M = ψ ∪ β + κ ∪ ξ' + c ∪ dv' + κ ∪ dv'`, `β = v ∪ ξ' + ξ ∪ v' + v ∪ dv'` and `dc = ψ ∪ ξ`. `d_kappa_cup`
shows `d(κ ∪ v') = 0`, since `κ ∪ v' = ψ · e(v, v')` is a character, so `M̃ - M = d(c ∪ v')`.

`stretch` proves `b̃ - b = β` from the relations of `b'_L`: for a group `H` with characters `y₁, y₂` and `b'` with
`b'(xy) = b'(x) + b'(y) + y₁(x) y₂(y)`, `γ : Fin 3 → H` and `h : G → Fin 3 → H`, with
`h'_i(g) = γ_{g i}⁻¹ h_i(g) γ_i`, `b(g) = Σᵢ b'(h_i(g))`, `b̃(g) = Σᵢ b'(h'_i(g))`, `ξ_k(g)_{g i} = y_k(h_i(g))`,
`v = (y₁ γ_i)`, `v' = (y₂ γ_i)`. `stretch_xi` gives `ξ̃_k = ξ_k + dv_k`.

The `mutant_*` theorems give each a data set on `ℤ/2` acting by swapping `0` and `1` where the conclusion of
`lemmaG` fails: without one of the six terms of `M̃ - M`, and with `c ∪ dv'` alone for `d(c ∪ v')`.
-/

namespace ThetaLaws.Ternary.InertBaseG

class Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  inv_mul : ∀ a : G, mul (inv a) a = one

class Act (G : Type) [Grp G] where
  act : G → Fin 3 → Fin 3
  act_one : ∀ i, act Grp.one i = i
  act_mul : ∀ g h i, act (Grp.mul g h) i = act g (act h i)

open Grp Act

section GroupFacts
variable {G : Type} [Grp G]

theorem mul_inv (a : G) : mul a (inv a) = one := by
  have h1 : mul (mul (inv (inv a)) (inv a)) (mul a (inv a)) = one := by
    rw [mul_assoc, ← mul_assoc (inv a) a (inv a), inv_mul a, one_mul, inv_mul]
  rwa [inv_mul (inv a), one_mul] at h1

theorem mul_one (a : G) : mul a one = a := by
  rw [← inv_mul a, ← mul_assoc, mul_inv, one_mul]

theorem inv_mul_rev (g h : G) : inv (mul g h) = mul (inv h) (inv g) := by
  have h1 : mul (mul (inv h) (inv g)) (mul g h) = one := by
    rw [mul_assoc, ← mul_assoc (inv g) g h, inv_mul g, one_mul, inv_mul h]
  calc inv (mul g h) = mul one (inv (mul g h)) := (one_mul _).symm
    _ = mul (mul (mul (inv h) (inv g)) (mul g h)) (inv (mul g h)) := by rw [h1]
    _ = mul (mul (inv h) (inv g)) (mul (mul g h) (inv (mul g h))) := mul_assoc _ _ _
    _ = mul (inv h) (inv g) := by rw [mul_inv, mul_one]

end GroupFacts

section Bits

def s3 (f : Fin 3 → Bool) : Bool := xor (f 0) (xor (f 1) (f 2))

theorem s3_xor (f g : Fin 3 → Bool) : s3 (fun i => xor (f i) (g i)) = xor (s3 f) (s3 g) := by
  unfold s3
  dsimp only
  generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2
  generalize g 0 = b0; generalize g 1 = b1; generalize g 2 = b2
  revert a0 a1 a2 b0 b1 b2; decide

theorem fin3_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem s3_perm (σ : Fin 3 → Fin 3) (hσ : ∀ i j, σ i = σ j → i = j) (f : Fin 3 → Bool) :
    s3 (fun i => f (σ i)) = s3 f := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := hσ _ _ h; revert this; decide
  have h02 : σ 0 ≠ σ 2 := fun h => by have := hσ _ _ h; revert this; decide
  have h12 : σ 1 ≠ σ 2 := fun h => by have := hσ _ _ h; revert this; decide
  unfold s3
  dsimp only
  generalize σ 0 = a at *
  generalize σ 1 = b at *
  generalize σ 2 = c at *
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl
  all_goals first
    | (exfalso; contradiction)
    | (generalize f 0 = x; generalize f 1 = y; generalize f 2 = z; revert x y z; decide)

end Bits

section Vectors

abbrev V := Fin 3 → Bool

def vadd (u v : V) : V := fun i => xor (u i) (v i)

def sc (b : Bool) (v : V) : V := fun i => b && v i

def e (u v : V) : Bool := s3 fun i => u i && v i

variable {G : Type} [Grp G] [Act G]

def gact (g : G) (v : V) : V := fun j => v (act (inv g) j)

theorem act_inj (g : G) (i j : Fin 3) (h : act g i = act g j) : i = j := by
  have := congrArg (act (inv g)) h
  rwa [← act_mul, ← act_mul, inv_mul, act_one, act_one] at this

theorem act_act_inv (g : G) (j : Fin 3) : act g (act (inv g) j) = j := by
  rw [← act_mul, mul_inv, act_one]

theorem gact_mul (g h : G) (v : V) : gact g (gact h v) = gact (mul g h) v := by
  funext j
  simp only [gact]
  rw [inv_mul_rev, act_mul]

theorem gact_vadd (g : G) (u v : V) : gact g (vadd u v) = vadd (gact g u) (gact g v) := rfl

theorem gact_sc (g : G) (b : Bool) (v : V) : gact g (sc b v) = sc b (gact g v) := rfl

theorem e_xor_left (u u' w : V) : e (vadd u u') w = xor (e u w) (e u' w) := by
  unfold e vadd
  rw [← s3_xor]
  congr 1; funext i
  generalize u i = a; generalize u' i = b; generalize w i = c
  revert a b c; decide

theorem e_xor_right (u w w' : V) : e u (vadd w w') = xor (e u w) (e u w') := by
  unfold e vadd
  rw [← s3_xor]
  congr 1; funext i
  generalize u i = a; generalize w i = b; generalize w' i = c
  revert a b c; decide

theorem e_sc_left (b : Bool) (u w : V) : e (sc b u) w = (b && e u w) := by
  unfold e sc s3
  dsimp only
  generalize u 0 = a0; generalize u 1 = a1; generalize u 2 = a2
  generalize w 0 = b0; generalize w 1 = b1; generalize w 2 = b2
  revert b a0 a1 a2 b0 b1 b2; decide

theorem e_sc_right (b : Bool) (u w : V) : e u (sc b w) = (b && e u w) := by
  unfold e sc s3
  dsimp only
  generalize u 0 = a0; generalize u 1 = a1; generalize u 2 = a2
  generalize w 0 = b0; generalize w 1 = b1; generalize w 2 = b2
  revert b a0 a1 a2 b0 b1 b2; decide

theorem e_gact (g : G) (u w : V) : e (gact g u) (gact g w) = e u w := by
  unfold e gact
  exact s3_perm (act (inv g)) (act_inj _) (fun i => u i && w i)

theorem e_comm (u w : V) : e u w = e w u := by
  unfold e s3
  dsimp only
  generalize u 0 = a0; generalize u 1 = a1; generalize u 2 = a2
  generalize w 0 = b0; generalize w 1 = b1; generalize w 2 = b2
  revert a0 a1 a2 b0 b1 b2; decide

end Vectors

section Cochains

variable {G : Type} [Grp G] [Act G]

/-- `dv`, the coboundary of a 0-cochain -/
def dV (v : V) (g : G) : V := vadd (gact g v) v

/-- `dc` for a `V`-valued 1-cochain -/
def dC (c : G → V) (g h : G) : V := vadd (c g) (vadd (gact g (c h)) (c (mul g h)))

/-- `dμ` for an 𝔽₂-valued 1-cochain -/
def dS (μ : G → Bool) (g h : G) : Bool := xor (μ g) (xor (μ h) (μ (mul g h)))

/-- `κ(g) = ψ(g) g v` -/
def kappa (ψ : G → Bool) (v : V) (g : G) : V := sc (ψ g) (gact g v)

/-- `(a ∪ v')(g) = e(a(g), g v')` for a 1-cochain `a` -/
def cupV (a : G → V) (v' : V) (g : G) : Bool := e (a g) (gact g v')

/-- `(v ∪ b)(g) = e(v, b(g))` -/
def cupZ (v : V) (b : G → V) (g : G) : Bool := e v (b g)

/-- `(ψ ∪ ξ)(g, h) = ψ(g) g ξ(h)` -/
def cupPsi (ψ : G → Bool) (ξ : G → V) (g h : G) : V := sc (ψ g) (gact g (ξ h))

/-- `(ψ ∪ μ)(g, h) = ψ(g) μ(h)` for an 𝔽₂-valued 1-cochain `μ` -/
def cupPsiS (ψ : G → Bool) (μ : G → Bool) (g h : G) : Bool := ψ g && μ h

/-- `(a ∪ b)(g, h) = e(a(g), g b(h))` for two 1-cochains -/
def cup11 (a b : G → V) (g h : G) : Bool := e (a g) (gact g (b h))

/-- `(A ∪ v')(g, h) = e(A(g, h), g h v')` for a 2-cochain `A` -/
def cup20 (A : G → G → V) (v' : V) (g h : G) : Bool := e (A g h) (gact (mul g h) v')

/-- `β = v ∪ ξ' + ξ ∪ v' + v ∪ dv'` -/
def beta (ξ ξ' : G → V) (v v' : V) (g : G) : Bool :=
  xor (cupZ v ξ' g) (xor (cupV ξ v' g) (cupZ v (dV v') g))

theorem id1 (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (v : V) (g h : G) :
    dC (kappa ψ v) g h = cupPsi ψ (dV v) g h := by
  funext j
  simp only [dC, kappa, cupPsi, dV, vadd, sc, gact]
  rw [hψ, inv_mul_rev, act_mul]
  generalize ψ g = a; generalize ψ h = b
  generalize v (act (inv g) j) = x; generalize v (act (inv h) (act (inv g) j)) = y
  revert a b x y; decide

theorem id2 (ψ : G → Bool) (v : V) (ξ' : G → V) (g h : G) :
    cup11 (kappa ψ v) ξ' g h = cupPsiS ψ (cupZ v ξ') g h := by
  simp only [cup11, kappa, cupPsiS, cupZ, e_sc_left, e_gact]

theorem id3 (ψ : G → Bool) (ξ : G → V) (v' : V) (g h : G) :
    cupPsiS ψ (cupV ξ v') g h = cup20 (cupPsi ψ ξ) v' g h := by
  simp only [cup20, cupPsi, cupPsiS, cupV, e_sc_left, ← gact_mul, e_gact]

theorem id4 (ψ : G → Bool) (v v' : V) (g h : G) :
    cupPsiS ψ (cupZ v (dV v')) g h = cup20 (cupPsi ψ (dV v)) v' g h := by
  simp only [cup20, cupPsi, cupPsiS, cupZ, dV, e_sc_left, e_xor_left, e_xor_right, gact_vadd,
    ← gact_mul, e_gact]
  generalize e v v' = a; generalize e v (gact h v') = b
  generalize ψ g = p
  revert p a b; decide

theorem id5 (c : G → V) (v' : V) (g h : G) :
    dS (cupV c v') g h = xor (cup20 (dC c) v' g h) (cup11 c (dV v') g h) := by
  simp only [dS, cupV, cup20, cup11, dC, dV, e_xor_left, e_xor_right, gact_vadd, ← gact_mul, e_gact]
  generalize e (c g) (gact g v') = a
  generalize e (c h) (gact h v') = b
  generalize e (c (mul g h)) (gact g (gact h v')) = d
  generalize e (c g) (gact g (gact h v')) = f
  revert a b d f; decide

end Cochains

section Conclusion

variable {G : Type} [Grp G] [Act G]

/-- the hypothesis `M̃ - M = ψ ∪ β + κ ∪ ξ' + c ∪ dv' + κ ∪ dv'` -/
def tilde (ψ : G → Bool) (ξ ξ' c : G → V) (v v' : V) (M : G → G → Bool) (g h : G) : Bool :=
  xor (M g h) (xor (cupPsiS ψ (beta ξ ξ' v v') g h) (xor (cup11 (kappa ψ v) ξ' g h)
    (xor (cup11 c (dV v') g h) (cup11 (kappa ψ v) (dV v') g h))))

/-- `μ = c ∪ v' + κ ∪ v'` -/
def mu (ψ : G → Bool) (c : G → V) (v v' : V) (g : G) : Bool :=
  xor (cupV c v' g) (cupV (kappa ψ v) v' g)

theorem kappa_cup (ψ : G → Bool) (v v' : V) (z : G) : cupV (kappa ψ v) v' z = (ψ z && e v v') := by
  simp only [cupV, kappa, e_sc_left, e_gact]

theorem d_kappa_cup (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (v v' : V) (g h : G) :
    dS (cupV (kappa ψ v) v') g h = false := by
  simp only [dS, kappa_cup, hψ]
  generalize ψ g = a; generalize ψ h = b; generalize e v v' = x
  revert a b x; decide

theorem cupPsiS_beta (ψ : G → Bool) (ξ ξ' : G → V) (v v' : V) (g h : G) :
    cupPsiS ψ (beta ξ ξ' v v') g h = xor (cupPsiS ψ (cupZ v ξ') g h)
      (xor (cupPsiS ψ (cupV ξ v') g h) (cupPsiS ψ (cupZ v (dV v')) g h)) := by
  simp only [cupPsiS, beta]
  generalize ψ g = p; generalize cupZ v ξ' h = a; generalize cupV ξ v' h = b
  generalize cupZ v (dV v') h = c
  revert p a b c; decide

theorem dS_mu (ψ : G → Bool) (c : G → V) (v v' : V) (g h : G) :
    dS (mu ψ c v v') g h = xor (dS (cupV c v') g h) (dS (cupV (kappa ψ v) v') g h) := by
  simp only [dS, mu]
  generalize cupV c v' g = a1; generalize cupV c v' h = a2; generalize cupV c v' (mul g h) = a3
  generalize cupV (kappa ψ v) v' g = b1; generalize cupV (kappa ψ v) v' h = b2
  generalize cupV (kappa ψ v) v' (mul g h) = b3
  revert a1 a2 a3 b1 b2 b3; decide

/-- Lemma G: `M̃ - M = d(c ∪ v' + κ ∪ v')` -/
theorem lemmaG (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (ξ ξ' c : G → V) (v v' : V)
    (M Mt : G → G → Bool) (hdc : ∀ g h, dC c g h = cupPsi ψ ξ g h)
    (hM : ∀ g h, Mt g h = tilde ψ ξ ξ' c v v' M g h) (g h : G) :
    xor (Mt g h) (M g h) = dS (mu ψ c v v') g h := by
  have e2 := id2 ψ v ξ' g h
  have e3 := id3 ψ ξ v' g h
  have e4 := id4 ψ v v' g h
  have e5c := id5 c v' g h
  have e5k := id5 (kappa ψ v) v' g h
  have h1 : cup20 (cupPsi ψ (dV v)) v' g h = cup20 (dC (kappa ψ v)) v' g h := by
    simp only [cup20]; rw [id1 ψ hψ v g h]
  have h2 : cup20 (cupPsi ψ ξ) v' g h = cup20 (dC c) v' g h := by
    simp only [cup20]; rw [hdc]
  rw [hM g h, dS_mu, e5c, e5k]
  simp only [tilde]
  rw [cupPsiS_beta, ← e2, e3, e4, h1, h2]
  generalize M g h = m
  generalize cup11 (kappa ψ v) ξ' g h = x1; generalize cup20 (dC c) v' g h = x2
  generalize cup20 (dC (kappa ψ v)) v' g h = x3; generalize cup11 c (dV v') g h = x4
  generalize cup11 (kappa ψ v) (dV v') g h = x5
  revert m x1 x2 x3 x4 x5; decide

/-- `κ ∪ v'` is closed, so `M̃ - M = d(c ∪ v')` -/
theorem lemmaG' (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (ξ ξ' c : G → V) (v v' : V)
    (M Mt : G → G → Bool) (hdc : ∀ g h, dC c g h = cupPsi ψ ξ g h)
    (hM : ∀ g h, Mt g h = tilde ψ ξ ξ' c v v' M g h) (g h : G) :
    xor (Mt g h) (M g h) = dS (cupV c v') g h := by
  rw [lemmaG ψ hψ ξ ξ' c v v' M Mt hdc hM g h, dS_mu, d_kappa_cup ψ hψ v v' g h]
  generalize dS (cupV c v') g h = x
  revert x; decide

end Conclusion

section Stretch

variable {G H : Type} [Grp G] [Act G] [Grp H]

/-- `y₁, y₂` characters of `H` and `db' = y₁ ∪ y₂`, that is `b'(xy) = b'(x) + b'(y) + y₁(x) y₂(y)` -/
structure Rel (y1 y2 b' : H → Bool) : Prop where
  y1_mul : ∀ x y, y1 (mul x y) = xor (y1 x) (y1 y)
  y2_mul : ∀ x y, y2 (mul x y) = xor (y2 x) (y2 y)
  b_mul : ∀ x y, b' (mul x y) = xor (b' x) (xor (b' y) (y1 x && y2 y))

theorem char_one (y : H → Bool) (hy : ∀ x z, y (mul x z) = xor (y x) (y z)) : y one = false := by
  have := hy one one
  rw [one_mul] at this
  generalize y one = a at *
  revert a this; decide

theorem char_inv (y : H → Bool) (hy : ∀ x z, y (mul x z) = xor (y x) (y z)) (x : H) :
    y (inv x) = y x := by
  have h1 := hy (inv x) x
  rw [inv_mul, char_one y hy] at h1
  generalize y (inv x) = a at *; generalize y x = b at *
  revert a b h1; decide

theorem b_one {y1 y2 b' : H → Bool} (r : Rel y1 y2 b') : b' one = false := by
  have h1 := r.b_mul one one
  rw [one_mul, char_one y1 r.y1_mul, char_one y2 r.y2_mul] at h1
  generalize b' one = a at *
  revert a h1; decide

theorem b_inv {y1 y2 b' : H → Bool} (r : Rel y1 y2 b') (x : H) :
    b' (inv x) = xor (b' x) (y1 x && y2 x) := by
  have h1 := r.b_mul x (inv x)
  rw [mul_inv, b_one r, char_inv y2 r.y2_mul] at h1
  generalize b' (inv x) = a at *; generalize b' x = b at *
  generalize y1 x = c at *; generalize y2 x = d at *
  revert a b c d h1; decide

/-- `h'_i(g) = γ_{g i}⁻¹ h_i(g) γ_i` -/
def hp (γ : Fin 3 → H) (h : G → Fin 3 → H) (g : G) (i : Fin 3) : H :=
  mul (inv (γ (act g i))) (mul (h g i) (γ i))

/-- `Σᵢ b'(h_i(g))` -/
def bsum (b' : H → Bool) (h : G → Fin 3 → H) (g : G) : Bool := s3 fun i => b' (h g i)

/-- `ξ(g)_{g i} = y(h_i(g))` -/
def xiOf (y : H → Bool) (h : G → Fin 3 → H) (g : G) : V := fun j => y (h g (act (inv g) j))

/-- `v_i = y(γ_i)` -/
def vOf (y : H → Bool) (γ : Fin 3 → H) : V := fun i => y (γ i)

theorem hp_expand {y1 y2 b' : H → Bool} (r : Rel y1 y2 b') (γ : Fin 3 → H) (h : G → Fin 3 → H) (g : G)
    (i : Fin 3) :
    b' (hp γ h g i) = xor (xor (b' (γ (act g i))) (y1 (γ (act g i)) && y2 (γ (act g i))))
      (xor (xor (b' (h g i)) (xor (b' (γ i)) (y1 (h g i) && y2 (γ i))))
        (xor (y1 (γ (act g i)) && y2 (h g i)) (y1 (γ (act g i)) && y2 (γ i)))) := by
  unfold hp
  simp only [r.b_mul, b_inv r, char_inv y1 r.y1_mul, r.y2_mul]
  generalize b' (γ (act g i)) = a1; generalize b' (γ i) = a2; generalize b' (h g i) = a3
  generalize y1 (γ (act g i)) = p1; generalize y2 (γ (act g i)) = p2
  generalize y1 (h g i) = q1; generalize y2 (h g i) = q2
  generalize y1 (γ i) = r1; generalize y2 (γ i) = r2
  revert a1 a2 a3 p1 p2 q1 q2 r1 r2; decide

/-- `b̃ - b = β` -/
theorem stretch {y1 y2 b' : H → Bool} (r : Rel y1 y2 b') (γ : Fin 3 → H) (h : G → Fin 3 → H) (g : G) :
    bsum b' (hp γ h) g =
      xor (bsum b' h g) (beta (xiOf y1 h) (xiOf y2 h) (vOf y1 γ) (vOf y2 γ) g) := by
  have step : bsum b' (hp γ h) g = s3 fun i =>
      xor (xor (b' (γ (act g i))) (y1 (γ (act g i)) && y2 (γ (act g i))))
        (xor (xor (b' (h g i)) (xor (b' (γ i)) (y1 (h g i) && y2 (γ i))))
          (xor (y1 (γ (act g i)) && y2 (h g i)) (y1 (γ (act g i)) && y2 (γ i)))) := by
    unfold bsum
    congr 1; funext i
    exact hp_expand r γ h g i
  have hR : s3 (fun i => b' (γ (act g i))) = s3 (fun i => b' (γ i)) :=
    s3_perm (act g) (act_inj g) (fun i => b' (γ i))
  have hD' : s3 (fun i => y1 (γ (act g i)) && y2 (γ (act g i))) = s3 (fun i => y1 (γ i) && y2 (γ i)) :=
    s3_perm (act g) (act_inj g) (fun i => y1 (γ i) && y2 (γ i))
  have hA : e (xiOf y1 h g) (gact g (vOf y2 γ)) = s3 (fun i => y1 (h g i) && y2 (γ i)) :=
    s3_perm (act (inv g)) (act_inj _) (fun i => y1 (h g i) && y2 (γ i))
  have hB : e (vOf y1 γ) (xiOf y2 h g) = s3 (fun i => y1 (γ (act g i)) && y2 (h g i)) := by
    have := s3_perm (act (inv g)) (act_inj _) (fun i => y1 (γ (act g i)) && y2 (h g i))
    rw [← this]
    unfold e vOf xiOf
    congr 1; funext j
    rw [act_act_inv]
  have hC : e (vOf y1 γ) (gact g (vOf y2 γ)) = s3 (fun i => y1 (γ (act g i)) && y2 (γ i)) := by
    have := s3_perm (act (inv g)) (act_inj _) (fun i => y1 (γ (act g i)) && y2 (γ i))
    rw [← this]
    unfold e vOf gact
    congr 1; funext j
    rw [act_act_inv]
  rw [step]
  simp only [s3_xor]
  unfold beta cupZ cupV dV
  rw [e_xor_right, hA, hB, hC, hR, hD']
  have hD : e (vOf y1 γ) (vOf y2 γ) = s3 (fun i => y1 (γ i) && y2 (γ i)) := rfl
  rw [hD]
  unfold bsum
  generalize s3 (fun i => b' (γ i)) = q
  generalize s3 (fun i => y1 (γ i) && y2 (γ i)) = q'
  generalize s3 (fun i => b' (h g i)) = p
  generalize s3 (fun i => y1 (h g i) && y2 (γ i)) = a
  generalize s3 (fun i => y1 (γ (act g i)) && y2 (h g i)) = b
  generalize s3 (fun i => y1 (γ (act g i)) && y2 (γ i)) = c
  revert q q' p a b c; decide

/-- `ξ̃_k = ξ_k + dv_k` -/
theorem stretch_xi (y : H → Bool) (hy : ∀ x z, y (mul x z) = xor (y x) (y z)) (γ : Fin 3 → H)
    (h : G → Fin 3 → H) (g : G) :
    xiOf y (hp γ h) g = vadd (xiOf y h g) (dV (vOf y γ) g) := by
  funext j
  simp only [xiOf, hp, vadd, dV, vOf, gact, hy, char_inv y hy, act_act_inv]
  generalize y (γ j) = a; generalize y (h g (act (inv g) j)) = b
  generalize y (γ (act (inv g) j)) = c
  revert a b c; decide

end Stretch

section Mutants

/-- `ℤ/2` as `Bool` with `xor` -/
instance : Grp Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  inv_mul := by decide

/-- the generator swaps `0` and `1` -/
instance : Act Bool where
  act g i := if g = true then (if i = 0 then 1 else if i = 1 then 0 else i) else i
  act_one := by decide
  act_mul := by decide

def vec (a b c : Bool) : V := fun i => if i = 0 then a else if i = 1 then b else c

def ψZ : Bool → Bool := id

def cZ : Bool → V := fun g => if g then vec true false false else vec false false false

def ξZ : Bool → V := fun g => if g then vec true true false else vec false false false

def ξ'Z : Bool → V := fun g => if g then vec false false false else vec true true false

def vZ : V := vec false true true

def v'Z : V := vec false true true

def MZ : Bool → Bool → Bool := fun _ _ => false

theorem ψZ_hom : ∀ g h : Bool, ψZ (Grp.mul g h) = xor (ψZ g) (ψZ h) := by decide

theorem dcZ : ∀ g h : Bool, ∀ j : Fin 3, dC cZ g h j = cupPsi ψZ ξZ g h j := by decide

def tildeFlags (f1 f2 f3 f4 f5 f6 : Bool) {G : Type} [Grp G] [Act G] (ψ : G → Bool) (ξ ξ' c : G → V)
    (v v' : V) (M : G → G → Bool) (g h : G) : Bool :=
  xor (M g h) (xor (f1 && cupPsiS ψ (cupZ v ξ') g h) (xor (f2 && cupPsiS ψ (cupV ξ v') g h)
    (xor (f3 && cupPsiS ψ (cupZ v (dV v')) g h) (xor (f4 && cup11 (kappa ψ v) ξ' g h)
      (xor (f5 && cup11 c (dV v') g h) (f6 && cup11 (kappa ψ v) (dV v') g h))))))

theorem tilde_eq_flags {G : Type} [Grp G] [Act G] (ψ : G → Bool) (ξ ξ' c : G → V) (v v' : V)
    (M : G → G → Bool) (g h : G) :
    tilde ψ ξ ξ' c v v' M g h = tildeFlags true true true true true true ψ ξ ξ' c v v' M g h := by
  simp only [tilde, tildeFlags, cupPsiS_beta]
  generalize M g h = m
  generalize cupPsiS ψ (cupZ v ξ') g h = a; generalize cupPsiS ψ (cupV ξ v') g h = b
  generalize cupPsiS ψ (cupZ v (dV v')) g h = c1; generalize cup11 (kappa ψ v) ξ' g h = d1
  generalize cup11 c (dV v') g h = e1; generalize cup11 (kappa ψ v) (dV v') g h = f1
  revert m a b c1 d1 e1 f1; decide

/-- the data meet the hypotheses of `lemmaG` and its conclusion holds -/
theorem data_ok : ∀ g h : Bool,
    xor (tildeFlags true true true true true true ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      dS (mu ψZ cZ vZ v'Z) g h := by decide

theorem mutant_psi_v_xi : ¬ ∀ g h : Bool,
    xor (tildeFlags false true true true true true ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      dS (mu ψZ cZ vZ v'Z) g h := by decide

theorem mutant_psi_xi_v : ¬ ∀ g h : Bool,
    xor (tildeFlags true false true true true true ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      dS (mu ψZ cZ vZ v'Z) g h := by decide

theorem mutant_psi_v_dv : ¬ ∀ g h : Bool,
    xor (tildeFlags true true false true true true ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      dS (mu ψZ cZ vZ v'Z) g h := by decide

theorem mutant_kappa_xi : ¬ ∀ g h : Bool,
    xor (tildeFlags true true true false true true ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      dS (mu ψZ cZ vZ v'Z) g h := by decide

theorem mutant_c_dv : ¬ ∀ g h : Bool,
    xor (tildeFlags true true true true false true ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      dS (mu ψZ cZ vZ v'Z) g h := by decide

theorem mutant_kappa_dv : ¬ ∀ g h : Bool,
    xor (tildeFlags true true true true true false ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      dS (mu ψZ cZ vZ v'Z) g h := by decide

/-- `c ∪ dv'` alone for `d(c ∪ v')` -/
theorem mutant_d_cup : ¬ ∀ g h : Bool,
    xor (tildeFlags true true true true true true ψZ ξZ ξ'Z cZ vZ v'Z MZ g h) (MZ g h) =
      cup11 cZ (dV v'Z) g h := by decide

theorem mutant_id5 : ¬ ∀ g h : Bool, dS (cupV cZ v'Z) g h = cup11 cZ (dV v'Z) g h := by decide

end Mutants

#print axioms lemmaG
#print axioms lemmaG'
#print axioms stretch
#print axioms stretch_xi
#print axioms d_kappa_cup
#print axioms data_ok
#print axioms mutant_psi_v_xi
#print axioms mutant_psi_xi_v
#print axioms mutant_psi_v_dv
#print axioms mutant_kappa_xi
#print axioms mutant_c_dv
#print axioms mutant_kappa_dv
#print axioms mutant_d_cup
#print axioms mutant_id5
#print axioms id1
#print axioms id2
#print axioms id3
#print axioms id4
#print axioms id5

end ThetaLaws.Ternary.InertBaseG
