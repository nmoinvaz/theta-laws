import sys
# usage: gen255.py kind k lo hi
kind,k,lo,hi=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
ns='ThetaLaws.Ternary.Inert255'
if kind=='cup':
    doc=f'''/-!
# Law (255), Step 5: `cup_eq_cor` for `{lo} ≤ g < {hi}`

`cup g h = cor g h` at the {(hi-lo)*96} pairs with `g` in the block and `h < 96`, by kernel evaluation. `Inert255.lean`
joins the blocks into `cup_eq_cor`; see `docs/lean-2.md`.
-/
'''
    body=f'''theorem cup_cor_{k} : ∀ j, j < {hi-lo} → ∀ h, h < 96 → cup ({lo} + j) h = cor ({lo} + j) h := by
  decide +kernel
'''
    names=[f'cup_cor_{k}']
    f=f'Inert255Cup{k}.lean'
else:
    doc=f'''/-!
# Law (255), Step 5: `group_ok` and `hcos_stab` for `{lo} ≤ g < {hi}`

The identity, inverse and closure checks of `Γ₀` and the stabilizer check of `hcos`, by kernel evaluation, at the `g`
of the block. `Inert255.lean` joins the blocks into `group_ok` and `hcos_stab`; see `docs/lean-2.md`.
-/
'''
    body=f'''theorem group_blk_{k} :
    ∀ j, j < {hi-lo} → mul 0 ({lo} + j) = {lo} + j ∧ mul ({lo} + j) 0 = {lo} + j ∧
      mul ({lo} + j) (ginv ({lo} + j)) = 0 ∧ ginv ({lo} + j) < 96 := by
  decide +kernel

theorem mul_blk_{k} : ∀ j, j < {hi-lo} → ∀ h, h < 96 → mul ({lo} + j) h < 96 := by
  decide +kernel

theorem hcos_blk_{k} : ∀ j, j < {hi-lo} → ∀ i, i < 3 → pm (gs (hcos ({lo} + j) i)) 0 = 0 := by
  decide +kernel
'''
    names=[f'group_blk_{k}',f'mul_blk_{k}',f'hcos_blk_{k}']
    f=f'Inert255Grp{k}.lean'
out=f'import ThetaLaws.Ternary.Inert255Def\n\n{doc}\nnamespace {ns}\n\n{body}\nend {ns}\n\n'+''.join(f'#print axioms {ns}.{n}\n' for n in names)
open(f'/home/sprite/w50/lean/ThetaLaws/Ternary/{f}','w').write(out)
print(f)
