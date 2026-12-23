import itertools
for N in (5,6,7,8):
    M=2**N
    pw=set()
    for a in range(M):
        for b in range(M):
            if (a+b)%2==1:
                # x^4
                re,im=a,b
                r2=(re*re-im*im)%M; i2=(2*re*im)%M
                r4=(r2*r2-i2*i2)%M; i4=(2*r2*i2)%M
                pw.add((r4,i4))
    # which (1+16m) classes are not 4th powers
    bad=[(m,n) for m in range(2**(N-4)) for n in range(2**(N-4)) if ((1+16*m)%M,(16*n)%M) not in pw]
    print(N,len(pw),"u=1+16(m,n) not 4th power mod 2^N:",len(bad),bad[:6])
    bad8=[(m,n) for m in range(2**(N-3)) for n in range(2**(N-3)) if ((1+8*m)%M,(8*n)%M) not in pw]
    print(N," 1+8 not:",len(bad8),bad8[:4])
