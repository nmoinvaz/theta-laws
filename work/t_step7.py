"""Step 7: ellrank at the eight base cases at efforts 0, 3, 8; Selmer rank C = r2+s (T=0)."""
import cypari2, sys, time
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
CUR = {43: [0,0,1,-860,9707], 163: [0,0,1,-2174420,1234136692]}
BASE = {43: [11, 23, 4, 52], 163: [43, 47, 4, 212]}
for d, ms in BASE.items():
    E = pari.ellinit(CUR[d]); a4 = -27*int(E[9]); a6 = -54*int(E[10])
    for m in ms:
        D = -m
        Et = pari.ellinit([0,0,0,a4*D*D, a6*D**3])
        row = []
        for eff in (0, 3, 8):
            r = pari.ellrank(Et, eff)
            row.append((int(r[0]), int(r[1]), int(r[2])))
        print(d, m, row, flush=True)
