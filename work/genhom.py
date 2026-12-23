import sys
k=int(sys.argv[1]); size=int(sys.argv[2]); lo=k*size
ns='ThetaLaws.Congruences.Models'
out=f'''import ThetaLaws.Congruences.ModelsDef

/-!
# Models of the hypotheses: the exponents of `chi` are characters, `{lo} ≤ y < {lo+size}`

`homRangeN {lo} {size}`, the test of `homAt` at the units `y` of the block, by kernel evaluation. `Models.lean`
joins the blocks into `hom0` to `hom3`; see `docs/lean-2.md`.
-/

namespace {ns}

theorem homBlk_{k} : homRangeN {lo} {size} = true := by decide +kernel

end {ns}

#print axioms {ns}.homBlk_{k}
'''
open(f'/home/sprite/w50/lean/ThetaLaws/Congruences/ModelsHom{k}.lean','w').write(out)
