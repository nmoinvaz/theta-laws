"""Each exact step of the proof of  P_np = (pi_n/conj pi_p)_2 P_n P_p, the sign lemma.
 G  : t odd, gcd(t,M)=1:  prod_{a=1}^{(M-1)/2} sl(a t varpi/pi_M) = (t/M) P_M          (Gauss lemma, Jacobi symbol)
 B  : y odd, gcd(y,n)=1:  prod_{a=1}^{n-1} sl(a y varpi/pi_n) = pi_n                   (full block)
 S2 : prod_{a''=1}^{(p-1)/2} sl(a'' conj(pi_n) varpi/pi_p) = (conj pi_n/pi_p)_2 P_p      (n | a part)
 L  : z_a - y a varpi/pi_n  in (1/pi_p)Lambda,  Lambda = (1+i) varpi Z[i] (units of varpi below), for y odd, y pi_p = 1
 mod pi_n
 S1 : prod_{a in S1} sl(z_a) = (pi_n/pi_p)_2 (pi_p/pi_n)_2 P_n                           (n not | a part)
Controls: even y (L fails), (conj pi_n/pi_p) replaced by (pi_n/pi_p), (pi_n/pi_p)_2 alone for S1."""

import numpy as np
from base import bs, gconj, gred, jacobi, pgood, piof, Plog, Pprod, sl

res = {k: [0, 0, 0] for k in ("G", "B", "S2", "L", "S1", "S1+S2=eps")}  # pass, total, control passes


def lat_in(zc, pi_p):
    """is zc (complex, = pi_p-multiple form) in (1/pi_p) Lambda, Lambda = (1+i)varpi Z[i]?  zc*pi_p/varpi in
    (1+i)Z[i]"""
    w = zc * complex(*pi_p)  # all points here are in units of varpi
    re, im = round(w.real), round(w.imag)
    return abs(w - complex(re, im)) < 1e-7 and (re + im) % 2 == 0


for n in [1, 5, 13, 17, 29, 65, 85]:
    for p in [q for q in range(5, 80) if pgood(q) and n % q]:
        for b in bs(n * n * p * p)[:4]:
            pin, pip = piof(b, n), piof(b, p)
            Pn, Pp = Pprod(pin, n), Pprod(pip, p)
            pic = complex(*pin)
            # y odd with y pi_p = 1 mod pi_n  (i -> b mod n)
            ppm = gred(pip, b, n) % n if n > 1 else 0
            y = pow(ppm, -1, n) if n > 1 else 1
            y = y if y % 2 else y + n
            # S2
            pc = gred(gconj(pin), b, p)  # conj(pi_n) mod pi_p  (i -> b mod p since pi_p | b-i)
            t = pc if pc % 2 else pc + p
            lhs = np.prod(
                [
                    complex(
                        sl(
                            np.array(
                                [a * complex(pin[0], -pin[1]) * 0 + a * (complex(pin[0], -pin[1])) / complex(*pip)]
                            )
                        )[0]
                    )
                    for a in range(1, (p - 1) // 2 + 1)
                ]
            )

            def leg(a):
                return jacobi(a % p, p)

            res["S2"][1] += 1
            res["S2"][0] += abs(lhs - leg(t) * Pp) < 1e-6
            res["S2"][2] += abs(lhs - leg(pc) * 0 - jacobi(gred(pin, b, p) % p, p) * Pp) < 1e-6
            if n > 1:
                # G for M = n with t = y
                z = np.arange(1, (n - 1) // 2 + 1) * y * complex(pin[0], -pin[1]) / n
                g = np.prod(sl(z))
                res["G"][1] += 1
                res["G"][0] += abs(g - jacobi(y % n, n) * Pn) < 1e-6
                res["G"][2] += abs(g - Pn) < 1e-6 and jacobi(y % n, n) == -1
                # B
                z = np.arange(1, n) * y * complex(pin[0], -pin[1]) / n
                bb = np.exp(np.sum(np.log(sl(z).astype(complex))))
                res["B"][1] += 1
                res["B"][0] += abs(bb - pin[0] - 1j * pin[1]) < 1e-6
                res["B"][2] += abs(bb - (pin[0] - 1j * pin[1])) < 1e-6
                # L, S1
                N = n * p
                zs, ok_l, ok_lc = [], True, True
                for a in range(1, (N - 1) // 2 + 1):
                    if a % n == 0:
                        continue
                    za = a * complex(pin[0] * pip[0] - pin[1] * pip[1], -(pin[0] * pip[1] + pin[1] * pip[0])) / N
                    d = za - y * a * complex(pin[0], -pin[1]) / n
                    ok_l &= lat_in(d, pip)
                    d2 = za - (y + 1) * a * complex(pin[0], -pin[1]) / n  # even multiplier: control
                    ok_lc &= lat_in(d2, pip)
                    zs.append(za)
                res["L"][1] += 1
                res["L"][0] += ok_l
                res["L"][2] += ok_lc
                s1 = np.exp(np.sum(np.log(sl(np.array(zs)).astype(complex))))
                pred = jacobi(gred(pin, b, p) % p, p) * jacobi(ppm, n)
                res["S1"][1] += 1
                res["S1"][0] += abs(s1 - pred * Pn) < 1e-6
                res["S1"][2] += abs(s1 - jacobi(gred(pin, b, p) % p, p) * Pn) < 1e-6
                # eps
                eps = np.exp(Plog(piof(b, N), N) - Plog(pin, n) - Plog(pip, p))
                res["S1+S2=eps"][1] += 1
                res["S1+S2=eps"][0] += abs(eps - pred * jacobi(gred(gconj(pin), b, p) % p, p)) < 1e-6
                res["S1+S2=eps"][2] += abs(eps - pred) < 1e-6
for k, (a, t, c) in res.items():
    print(f"{k:11s} pass {a:5d} of {t:5d};  control passes {c}")
