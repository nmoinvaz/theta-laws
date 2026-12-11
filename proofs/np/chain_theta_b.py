"""Theta side of (16): a_np (from theta values at tau_np) == r^m pi_n(r)^(2m) E^+_m(n)(r) mod p, and the even line.
a_np  = theta(tau_np) / ( -(i/pi_np)_4 theta_3(i)/2 P_np ),   a'_np = theta(tau_np+1/2) / ( -(-2/pi_np)_4 theta_4(i)/2
P_np )
with b' = b mod n^2 (b of twisted.py), both b' mod p^2; r = -b' mod p (canonical prime, conj pi_p -> 0).
Right sides from composite.law (the README's (16)); controls: no pi_n(r)^(2m); wrong root r' = +b'."""

import sys
import numpy as np
from base import bs, pgood, piof, Plog
from square import quartic, TH3, TH4, theta, tunnell
from twisted import sequences
from composite import law, sym4

TOP = int(sys.argv[1]) if len(sys.argv) > 1 else 15  # p <= 4*TOP+1
bases = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [1, 5, 13, 17, 29, 65]
# per line: pass, total, control without the symbol, control at the wrong root, informative total, control
# without the symbol on the informative, control with pi_n at the other root on the informative
cnt = {k: [0, 0, 0, 0, 0, 0, 0] for k in ("odd", "even")}
sgn = {"odd": [0, 0], "even": [0, 0]}  # a == +Tunnell, a == -Tunnell

for n in bases:
    for bn in bs(n * n):
        if n == 1 and bn != 0:
            continue
        s = sequences(n, TOP, b=bn)
        for p in [q for q in range(5, 4 * TOP + 2) if pgood(q) and n % q]:
            N = n * p
            for bp in bs(N * N):
                if bp % (n * n) != bn % (n * n):
                    continue
                piN = piof(bp, N)
                PN = np.exp(Plog(piN, N))
                u_odd = 1j ** (quartic(lambda i: i, piN, N) if N > 1 else 0)
                u_even = 1j ** (quartic(lambda i: -2, piN, N))
                th_o = theta(N, bp)
                th_e = theta(N, bp + N * N)
                a_o = th_o / (-u_odd * TH3 / 2 * PN)
                a_e = th_e / (-u_even * TH4 / 2 * PN)
                for which, a in (("odd", a_o), ("even", a_e)):
                    assert abs(a.imag) < 1e-6 and abs(a.real - round(a.real)) < 1e-6, (n, p, bp, which, a)
                    a = round(a.real)
                    tn = tunnell(N)[0 if which == "odd" else 1]
                    sgn[which][0] += a == tn
                    sgn[which][1] += a == -tn and tn != 0
                    r = (-bp) % p
                    rhs = law(s, p, r, which)
                    rhs_c = law(s, p, r, which, control=True)
                    rhs_w = law(s, p, p - r, which)
                    sym_r, sym_o = sym4(s["pi"], p, r), sym4(s["pi"], p, p - r)
                    rhs_o = (
                        rhs * pow(r, (2 * (sym_o - sym_r)) % 4, p) % p
                    )  # pi_n evaluated at the other root, rest unchanged
                    info = n > 1 and rhs % p != 0 and sym_r % 2 == 1  # pi_n(r)^(2m) = r^(2 sym_r) = -1
                    cnt[which][1] += 1
                    cnt[which][0] += (a - rhs) % p == 0
                    cnt[which][2] += (a - rhs_c) % p == 0
                    cnt[which][3] += (a - rhs_w) % p == 0
                    if info:
                        cnt[which][4] += 1
                        cnt[which][5] += (a - rhs_c) % p == 0
                        cnt[which][6] += (a - rhs_o) % p == 0
        print("base", n, "done", flush=True)
for w in ("odd", "even"):
    c = cnt[w]
    print(
        f"{w}: a_np == RHS mod p at {c[0]} of {c[1]} (n,p,b'); control without pi_n(r)^2m: {c[2]}; wrong root: {c[3]};"
        f" informative (n>1, RHS != 0, pi_n(r)^(2m) = -1): {c[4]}: control without the symbol {c[5]}, with pi_n at "
        f"the other root {c[6]};"
        f" a_np == +Tunnell: {sgn[w][0]}, == -Tunnell (nonzero): {sgn[w][1]}"
    )
