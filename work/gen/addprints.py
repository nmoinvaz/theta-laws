import re,sys
base='/home/sprite/w42/lean/ThetaLaws/Congruent/'
files={'GWRing':['ThetaLaws.Congruent'],'CharSumW':None,'GaussSumW':None,'CSymModel':None,'CubicGauss':None,'CubicTwo':None,'Frobenius':None,'CubicRecip':None,'Law1112Cubic':None}
def top_names(src):
    # track namespace stack, collect theorem/def/structure/instance names
    ns=[]; out=[]
    for line in src.split('\n'):
        m=re.match(r'^namespace\s+(\S+)',line)
        if m: ns.append(m.group(1)); continue
        m=re.match(r'^end\s+(\S+)\s*$',line)
        if m and ns and ns[-1]==m.group(1): ns.pop(); continue
        if re.match(r'^(section|end)\b',line): continue
        m=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(theorem|def|structure|instance)\s+([^\s:({\[]+)',line)
        if m:
            kind,name=m.groups()
            if kind=='instance' and (name.startswith(':') or name==''): continue
            if '.{' in name: continue
            full='.'.join(ns+[name]) if not name.startswith('_root_') else name[7:]
            out.append(full)
    return out
for f in files:
    p=base+f+'.lean'
    s=open(p).read()
    # strip existing prints
    s='\n'.join(l for l in s.split('\n') if not l.startswith('#print axioms')).rstrip('\n')+'\n'
    names=top_names(s)
    s+='\n'+'\n'.join('#print axioms '+n for n in names)+'\n'
    open(p,'w').write(s)
    print(f,len(names))
