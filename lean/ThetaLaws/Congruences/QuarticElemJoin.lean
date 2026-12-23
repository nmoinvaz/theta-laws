import ThetaLaws.Congruences.Quartic
import ThetaLaws.Congruences.QuarticElem

/-!
# (127): `law127_finite` for a symbol on elements

`proofs/root-numbers-higher.md`, Proposition Q. `QuarticElem.ElemSymbol4.hbC` has the fields `lt`, `mul_left` and
`mul_right` of `Quartic.Symbol4`, from a symbol on elements and `GaussHensel.hensel_four`, so `symbolOfElem` builds a
`Symbol4` from an element symbol and PARI's values, and `law127_finite_elem` is `law127_finite` for it. The class
bimultiplicativity that `Quartic.Symbol4` takes as a field, with `1 + 32𝒪 ⊂ K_𝔮^{*4}` behind it, is then proved.

This file is not imported by `ThetaLaws.lean` and has not been built: `Quartic.lean` peaks near 5 GB. `symbolOfElem`
was checked against a verbatim copy of `mul32`, `isU`, `rowCls`, `colCls`, `s4` and the fields of `Symbol4`.
-/

namespace ThetaLaws.Congruences.Quartic

open PropTEval Local2

def symbolOfElem (E : QuarticElem.ElemSymbol4)
    (hp : ∀ i j, i < 6 → j < 4 → E.hbC (rowCls i) (colCls j) = s4 i j) : Symbol4 where
  hb := E.hbC
  lt := E.hbC_lt
  mul_left a b c ha hb hc := E.hbC_mul_left a b c ha hb hc
  mul_right a b c ha hb hc := E.hbC_mul_right a b c ha hb hc
  pari_hilb4 := hp

theorem law127_finite_elem (E : QuarticElem.ElemSymbol4)
    (hp : ∀ i j, i < 6 → j < 4 → E.hbC (rowCls i) (colCls j) = s4 i j) (Q : RootRam.F1.Symbol2)
    (tate : Nat → Nat → Nat → Nat) (pari_elllocalred : ∀ m n y, tate m n y = tateBit m n y) :
    checkAll (fun i e => (symbolOfElem E hp).hb (rowCls i) (0, prodGen e))
      (fun i => (symbolOfElem E hp).hb (rowCls i) (1, 1))
      (RootRam.symOf RootRam.K1 RootRam.F1 (1, 1) Q.hb) tate = true :=
  law127_finite (symbolOfElem E hp) Q tate pari_elllocalred

end ThetaLaws.Congruences.Quartic
