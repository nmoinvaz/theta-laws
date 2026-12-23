import re,sys
def process(path):
    s=open(path).read()
    # drop existing print axioms lines
    lines=[l for l in s.split('\n') if not l.startswith('#print axioms')]
    s='\n'.join(lines).rstrip()+'\n'
    ns=[]
    names=[]
    for l in s.split('\n'):
        m=re.match(r'\s*namespace\s+(\S+)',l)
        if m and not l.startswith('  ') or (m and l.startswith('namespace')):
            if m: ns.append(m.group(1)); continue
        m=re.match(r'^end\s+(\S+)\s*$',l)
        if m and ns and m.group(1)==ns[-1]:
            ns.pop(); continue
        m=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?(theorem|def|instance)\s+(\S+)',l)
        if m:
            kind,name=m.group(1),m.group(2)
            if kind=='instance' and not re.match(r'^[A-Za-z_]\w*$',name): continue
            if name.startswith('(') or name.startswith('{') or name.startswith('['): continue
            if kind=='instance' and (':' == name[0:1]): continue
            if name.startswith('_root_.'):
                full=name[len('_root_.'):]
            else:
                full='.'.join(ns+[name]) if ns else name
            names.append(full)
    seen=[];[seen.append(n) for n in names if n not in seen]
    s+='\n'+'\n'.join('#print axioms '+n for n in seen)+'\n'
    open(path,'w').write(s)
    print(path,len(seen))
for p in sys.argv[1:]: process(p)
