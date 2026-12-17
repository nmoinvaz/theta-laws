import ThetaLaws.TwoAdic.FormReduce
import ThetaLaws.TwoAdic.Frob
import ThetaLaws.TwoAdic.Redei3Data

/-!
# Lemma 12: the forms of `redei3.py`, over `𝔽₄`

`page3` is `page_form`, the page's `M` or `M̂` as a form over `𝔽₄`, and `selmer3` is `selmer_form`, the `𝔽₄`-Selmer
matrix, built from the local images of `Redei3Data.lean` by annihilators under the sesquilinear form
`H(d, e) = Σ (b, b')_v d_b e_b'²`. Coefficients are on `m, ℓ, ℓ'`. Where its `s` is not the page's, the Selmer form
is taken after `frobF`. `cases3` lists the 56 cases of `part3`: line and class of `(Σm, Σℓ, Σℓ')` with `Σm = k₃`.
-/

namespace ThetaLaws.TwoAdic

/-- an `𝔽₂` bit in `𝔽₄` -/
def b4 (x : Bool) : F4 := if x then .i else .o

/-- `redei3.VEC`, on `m, ℓ, ℓ'` -/
def vec3 : String → List F4
  | "m" => [.i, .o, .o]
  | "l" => [.o, .i, .o]
  | "l2" => [.o, .o, .i]
  | "l2m" => [.i, .o, .i]
  | "ll2" => [.o, .i, .i]
  | "lml2" => [.i, .i, .i]
  | _ => [.o, .o, .o]

/-- the symbols of `−1, 2, √−3` at `𝔭`: `m, ℓ', ℓ` -/
def symb3 : List (List F4) := [vec3 "m", vec3 "l2", vec3 "l"]

/-- `cls₂` of a primary `λ` with bit `n` -/
def lambda2 : String → Nat
  | "m" => 8 | "l" => 2 | "l2" => 12 | _ => 0

/-- `redei3.Form(s, S, Φ, Ψ, C)`: `σ = s + (Σℓ + Σm + 1) m + (Σm) ℓ` -/
def mk3 (s S : List F4) (Phi Psi C : List (List F4)) : Form F4 :=
  { d := 3, s := s, S := S, Phi := Phi, Psi := Psi, C := C, zero := 0,
    sigma := addV s [getK S 1 + getK S 0 + 1, getK S 0, 0] }

/-- `page_form(s, b, S)`: core row sums `s + w m`, and the border `(x, y, e)` if any -/
def page3 (s : String) (b : List (String × String × Nat)) (S : List F4) : Form F4 :=
  let sc := addV (vec3 s) [.w, .o, .o]
  match b with
  | [(x, y, e)] => mk3 (addV sc (vec3 x)) S [vec3 x] [vec3 y] [[F4.ofCode e + dotK 3 (vec3 y) S]]
  | _ => mk3 sc S [] [] []

/-- `herm(d, e)`: `Σ_(b, b') (b, b')_v d_b e_b'²` -/
def herm (n : Nat) (hil : List (List Nat)) (d e : List F4) : F4 :=
  sumN n fun b => sumN n fun b2 => if getM' hil b b2 then getK d b * (getK e b2 * getK e b2) else 0
where getM' (h : List (List Nat)) (b b2 : Nat) : Bool := ((h.getD b []).getD b2 0) == 1

/-- the `𝔽₄`-span of a basis -/
def span4 (n : Nat) : List (List F4) → List (List F4)
  | [] => [tab n fun _ => .o]
  | v :: vs => (span4 n vs).flatMap fun x => [F4.o, .i, .w, .w2].map fun c => addV x (smulV c v)

/-- `perp`: an `𝔽₄`-basis of the annihilator of `Wv` under `herm`, greedily in `itertools.product` order -/
def perp4 (Wv : List (List F4)) (n : Nat) (hil : List (List Nat)) : List (List F4) :=
  let allv := (prodK n).filter fun e => Wv.all fun w => herm n hil w e == .o
  allv.foldl (fun basis e => if (span4 n basis).contains e then basis else basis ++ [e]) []

/-- the bits of a class as an `𝔽₄`-vector -/
def bitsF4 (n c : Nat) : List F4 := tab n fun b => b4 ((c >>> b) % 2 == 1)

/-- `coeff(c, e)`: `H(c ⊗ 1, e)` -/
def coeff3 (n : Nat) (hil : List (List Nat)) (c : Nat) (e : List F4) : F4 := herm n hil (bitsF4 n c) e

/-- an image of the data, as `𝔽₄`-vectors -/
def imgF4 (img : List (List (List Nat))) (c : Nat) : List (List F4) := (img.getD c []).map (·.map F4.ofCode)

/-- the unit data of `Redei3Data.unit3` -/
def unitData3 (u : String) : List (List Nat) := ((unit3.find? (·.1 == u)).map (·.2)).getD []

/-- `selmer_form(u, k₃ odd, S)`: the `𝔽₄`-Selmer matrix -/
def selmer3 (u : String) (S : List F4) : Form F4 :=
  let M := getK S 0 == .i
  let L := getK S 1 == .i
  let L2 := getK S 2 == .i
  let dat := (unitData3 u).getD ((if M then 2 else 0) + (if L then 1 else 0)) []
  let g := (dat.drop 2).map fun x => b4 (x == 1)
  let s := addV (combo g symb3) [.w, .o, .o]
  let pi2 := (if M then 8 else 0) ^^^ (if L then 2 else 0) ^^^ (if L2 then 12 else 0)
  let rows2 := (perp4 (imgF4 img3at2 (dat.getD 0 0 ^^^ pi2)) 4 hil3at2).map fun e =>
    (["m", "l", "l2"].map fun n => coeff3 4 hil3at2 (lambda2 n) e,
      (gen3cls.getD 0 []).map fun x => coeff3 4 hil3at2 x e)
  let rows3 := (perp4 (imgF4 img3at3 (dat.getD 1 0)) 2 hil3at3).map fun e =>
    ([F4.o, .o, .o], (gen3cls.getD 1 []).map fun x => coeff3 2 hil3at3 x e)
  let rows := rows2 ++ rows3
  mk3 s S symb3 (rows.map (·.1)) (rows.map (·.2))

/-- a case of `part3`: law, unit, `s`, border, `S` -/
structure Case3 where
  law : Nat
  u : String
  k3odd : Bool
  s : String
  b : List (String × String × Nat)
  S : List F4
  deriving Repr

/-- the classes of `(Σm, Σℓ, Σℓ')` with `Σm = k₃`, in `itertools.product` order -/
def sums3 (k3odd : Bool) : List (List F4) :=
  ((prodK 3 : List (List Bool)).filter fun S => getK S 0 == k3odd).map (·.map b4)

/-- the 56 cases -/
def cases3 : List Case3 :=
  laws3.flatMap fun (law, u, odd, s, b) =>
    (sums3 odd).map fun S => { law := law, u := u, k3odd := odd, s := s, b := b, S := S }

def Case3.page (c : Case3) : Form F4 := page3 c.s c.b c.S

/-- the Selmer form, after `x ↦ x²` where its `s` is not the page's -/
def Case3.selmer (c : Case3) : Form F4 := selmer3 c.u c.S

def Case3.frob (c : Case3) : Bool := !(c.selmer.s == c.page.s)

def Case3.selmerF (c : Case3) : Form F4 := if c.frob then frobF c.selmer else c.selmer

/-- `part3`'s check: the same `s`, possibly after `x ↦ x²`, and the reduction matches with one zero column more -/
def Case3.check (c : Case3) : Bool :=
  c.selmerF.s == c.page.s && checkCase candsF4 [.o, .i, .w, .w2] 12 c.selmerF c.page 1

end ThetaLaws.TwoAdic
