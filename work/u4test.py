import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
for N, d in ((484, 11),):
    mf = pari.mfinit([N, pari("3/2")], 1)
    dim = int(pari.mfdim(mf))
    B = 400
    C = pari.mfcoefs(mf, 4*B)          # rows 0..4B
    # U(4) f has coefficients a(4n)
    U = pari.matrix(B+1, dim, [C[4*n, j] for n in range(B+1) for j in range(dim)])
    r0 = int(pari.matrank(C))  # dim
    Cs = pari.matrix(B+1, dim, [C[n, j] for n in range(B+1) for j in range(dim)])
    r1 = int(pari.matrank(pari.concat(Cs, U)))
    print("dim", dim, "rank of space to B", int(pari.matrank(Cs)), "rank with U4 images", r1, "(U(4) maps S(484) into itself iff equal)")
