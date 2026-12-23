import re,sys,ast
txt=open(sys.argv[1]).read().split("\n## ")
for blk in txt:
    head=blk.split("\n")[0][:90]
    sets=entries=twists=fb=0
    ctl={}
    b1cnt=0
    for l in blk.split("\n"):
        m=re.match(r"d = \d+: (\d+) sets, (\d+) entries, (\d+) twists, failures 0, ellrank\(F\) fallbacks (\d+), b_2 = 1 at (\d+); α → 2α changes b_2 and the parity together at (\d+) entries, b_2 = 1 at (\d+)",l)
        if m:
            a=list(map(int,m.groups()))
            sets+=a[0];entries+=a[1];twists+=a[2];fb+=a[3];b1cnt+=a[4]; ctl['2a']=ctl.get('2a',0)+a[6]
            m2=re.search(r"controls fail at (\{.*\});",l)
            d=ast.literal_eval(m2.group(1))
            for k,v in d.items(): ctl[k[:6]]=ctl.get(k[:6],0)+v
            m3=re.search(r"all (\d+) solutions α: b_2 = parity at (\d+)",l)
            if m3: ctl['all']=ctl.get('all',0)+int(m3.group(1)); ctl['allok']=ctl.get('allok',0)+int(m3.group(2))
    print(head); print(sets,entries,twists,fb,b1cnt,ctl)
