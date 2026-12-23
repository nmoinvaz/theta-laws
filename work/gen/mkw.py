import re,sys
base='/home/sprite/w42/lean/ThetaLaws/Congruent/'
def load(n):
    s=open(base+n).read()
    return '\n'.join(l for l in s.split('\n') if not l.startswith('#print'))
def prints(s,ns):
    out=[]
    for m in re.finditer(r'^(?:theorem|def|instance)\s+(\S+)',s,re.M):
        pass
    return out
# CharSumW
s=load('CharSum.lean')
a=s.index('/-! ## Permutations')
b=s.index('end perms')+len('end perms')
s=s[:a]+s[b:]
# drop nat_cong and dvd_of_mod_one
def drop(s,start_marker,end_marker):
    a=s.index(start_marker); b=s.index(end_marker,a)
    return s[:a]+s[b:]
s=drop(s,'theorem nat_cong','theorem one ')
s=drop(s,'theorem dvd_of_mod_one','theorem jac_term')
s=s.replace('GI','GW').replace('Ch p','ChW p').replace('structure Ch ','structure ChW ').replace('namespace Ch\n','namespace ChW\n').replace('end Ch\n','end ChW\n')
s=s.replace('Ch.sum_zero','ChW.sum_zero').replace('Ch.jac_sum','ChW.jac_sum')
s=s.replace('ThetaLaws.Congruent.CharSum\n','ThetaLaws.Congruent.CharSumW\n')
s=s.replace('import ThetaLaws.Congruent.GIRing','import ThetaLaws.Congruent.GWRing').replace('import ThetaLaws.Congruent.GroupAlg','import ThetaLaws.Congruent.CharSum\nimport ThetaLaws.Congruent.GroupAlg')
s=s.replace('open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent GW','open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent\n  ThetaLaws.Congruent.CharSum GW')
open('/home/sprite/w42/work/gen/CharSumW.raw','w').write(s)
# GaussSumW
g=load('GaussSum.lean')
g=g.replace('GI','GW').replace('Ch p','ChW p')
g=g.replace('Ch.neg_one','ChW.neg_one').replace('Ch.f_zero','ChW.f_zero').replace('Ch.jac_sum','ChW.jac_sum').replace('Ch.sum_zero','ChW.sum_zero')
g=g.replace('_root_.ThetaLaws.Congruent.CharSum.Ch.sq','_root_.ThetaLaws.Congruent.CharSumW.ChW.sq')
g=g.replace('import ThetaLaws.Congruent.CharSum\n','import ThetaLaws.Congruent.CharSumW\nimport ThetaLaws.Congruent.GaussSum\n')
open('/home/sprite/w42/work/gen/GaussSumW.raw','w').write(g)
