import cypari2
pari = cypari2.Pari()
for N in (3698, 8978):
    print(N, "dim S_2 =", pari(f"mfdim([{N},2],1)"), "dim E_2 =", pari(f"mfdim([{N},2],3)"), "dim M_2 =", pari(f"mfdim([{N},2],4)"))
