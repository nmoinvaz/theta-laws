/-!
# Law (255): the group `Γ₀` and the cochains of Step 5, `proofs/inert-255.md`

The definitions of `Inert255.lean`: the group `Γ₀ = (V ⊕ V) ⋊ S₃` of order 96 as the numbers `g < 96`, the cup
product `cup` of `ξ₁, ξ₂` and the corestriction `cor` of `y₁ ∪ y₂`. The finite checks are split over
`Inert255Grp0.lean` and `Inert255Grp1.lean` (`group_ok`, `hcos_stab`) and `Inert255Cup0.lean` to `Inert255Cup5.lean`
(`cup_eq_cor`), one block of `g` per file, and `Inert255.lean` joins them. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Ternary.Inert255

/-! ## The group `Γ₀` -/

/-- coordinate `i` of the `a`-th vector of `V`, in the order 000, 011, 101, 110 -/
def vc (a i : Nat) : Nat := if i = 0 then a / 2 else if i = 1 then a % 2 else (a / 2 + a % 2) % 2

/-- the index of the vector of `V` with first coordinates `x₀, x₁` -/
def vi (x0 x1 : Nat) : Nat := 2 * x0 + x1

def vadd (a b : Nat) : Nat := vi ((vc a 0 + vc b 0) % 2) ((vc a 1 + vc b 1) % 2)

/-- the `s`-th permutation of `{0, 1, 2}` at `i`, in the order 012, 021, 102, 120, 201, 210 -/
def pm (s i : Nat) : Nat :=
  let lo := if s / 2 = 0 then 1 else 0
  let hi := if s / 2 = 2 then 1 else 2
  if i = 0 then s / 2 else if i = 1 then (if s % 2 = 0 then lo else hi) else (if s % 2 = 0 then hi else lo)

/-- the index of the permutation with values `p₀, p₁` at 0 and 1 -/
def pidx (p0 p1 : Nat) : Nat := 2 * p0 + (if p1 < 3 - p0 - p1 then 0 else 1)

def pinv (s i : Nat) : Nat := if pm s 0 = i then 0 else if pm s 1 = i then 1 else 2

def pinvIdx (s : Nat) : Nat := pidx (pinv s 0) (pinv s 1)

def comp (s t : Nat) : Nat := pidx (pm s (pm t 0)) (pm s (pm t 1))

/-- `(σx)ᵢ = x_{σ⁻¹(i)}` -/
def act (s a : Nat) : Nat := vi (vc a (pinv s 0)) (vc a (pinv s 1))

/-- `g = 24a + 6b + s` is `(a, b, σ_s)`, with `a = ξ₁(g)` and `b = ξ₂(g)` -/
def ga (g : Nat) : Nat := g / 24
def gb (g : Nat) : Nat := g / 6 % 4
def gs (g : Nat) : Nat := g % 6
def mk (a b s : Nat) : Nat := 24 * a + 6 * b + s

/-- `(a, b, σ)(a', b', σ') = (a + σa', b + σb', σσ')` -/
def mul (g h : Nat) : Nat :=
  mk (vadd (ga g) (act (gs g) (ga h))) (vadd (gb g) (act (gs g) (gb h))) (comp (gs g) (gs h))

def ginv (g : Nat) : Nat :=
  mk (act (pinvIdx (gs g)) (ga g)) (act (pinvIdx (gs g)) (gb g)) (pinvIdx (gs g))

/-- `(ξ₁ ∪ ξ₂)(g, h) = e(ξ₁(g), g ξ₂(h))` -/
def cup (g h : Nat) : Nat := (vc (ga g) 0 * vc (act (gs g) (gb h)) 0 + vc (ga g) 1 * vc (act (gs g) (gb h)) 1 +
  vc (ga g) 2 * vc (act (gs g) (gb h)) 2) % 2

/-- the coset representative `sᵢ = (0, 0, σ)` with `σ(0) = i` -/
def tr (i : Nat) : Nat := mk 0 0 (2 * i)

/-- `hᵢ(g) = s_{g(i)}⁻¹ g sᵢ`, in the stabilizer of the coordinate 0 -/
def hcos (g i : Nat) : Nat := mul (ginv (tr (pm (gs g) i))) (mul g (tr i))

/-- `y₁` and `y₂` on the stabilizer: coordinate 0 of `ξ₁` and of `ξ₂` -/
def y1 (h : Nat) : Nat := vc (ga h) 0
def y2 (h : Nat) : Nat := vc (gb h) 0

/-- `Cor(y₁ ∪ y₂)(g, h) = Σᵢ y₁(h_{h(i)}(g)) y₂(hᵢ(h))` -/
def cor (g h : Nat) : Nat :=
  (y1 (hcos g (pm (gs h) 0)) * y2 (hcos h 0) + y1 (hcos g (pm (gs h) 1)) * y2 (hcos h 1) +
    y1 (hcos g (pm (gs h) 2)) * y2 (hcos h 2)) % 2

end ThetaLaws.Ternary.Inert255
