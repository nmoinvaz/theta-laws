import cmath, math, random
def th(t): return sum(cmath.exp(2j*math.pi*n*n*t) for n in range(-80,81))
vt = lambda W,Z: sum(cmath.exp(2j*math.pi*(n*n*W+n*Z)) for n in range(-80,81))
random.seed(1)
for trial in range(8):
    c=4*random.randint(1,3); delta=random.choice([x for x in range(-15,16) if math.gcd(x,c)==1])
    a=pow(delta,-1,c); b=(a*delta-1)//c
    w=complex(random.uniform(-.5,.5),random.uniform(.3,.6)); z=complex(random.uniform(-.5,.5),random.uniform(-.2,.2))
    gw=(a*w+b)/(c*w+delta)
    v=th(gw)/(cmath.sqrt(c*w+delta)*th(w))
    lhs=vt(gw,z/(c*w+delta)); 
    for s in (1,-1):
        rhs=v*cmath.sqrt(c*w+delta)*cmath.exp(s*2j*math.pi*c*z*z/(4*(c*w+delta)))*vt(w,z)
        print(trial,c,delta,s,abs(lhs-rhs)/abs(lhs), gw.imag)
