import ThetaLaws.Congruences.ModelsDef

/-!
# Models of the hypotheses: `form` takes PARI's values

`pari_values`, the 24 values of `form` on the rows and columns of `S4`, by kernel evaluation. `Models.lean` uses it
for `symbol4`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.Models

/-- `form` takes PARI's values on the rows and columns of `S4`, rows `-1` and `i` included -/
theorem pari_values :
    ∀ i, i < 6 → ∀ j, j < 4 → (form (Quartic.rowCls i) (Quartic.colCls j)).val = Quartic.s4 i j := by
  decide +kernel

end ThetaLaws.Congruences.Models

#print axioms ThetaLaws.Congruences.Models.pari_values
