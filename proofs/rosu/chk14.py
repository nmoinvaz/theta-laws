"""Checks for the proof of (14).  usage: python proofs/rosu/chk14.py [--full 800] [--sample 2000] [--alg 6000]
Each check prints  passes / total  and its control."""

import sys
import argparse
import random
from base import W, gauss3, primes
from th import theta
from t2 import chi_table
from eta import eta, mp
from setup14 import C, Rsum, cnt, nA, pick_b

ap = argparse.ArgumentParser()
ap.add_argument("--alg", type=int, default=6000)
ap.add_argument("--sample", type=int, default=2000)
ap.add_argument("--full", type=int, default=800)
args = ap.parse_args()


# ---- Part I: algebra, all p = 1 mod 18 below --alg
for p in primes(args.alg):
    a, b_, w1, b = pick_b(p)
    pi = -(a + b_ * W)
    wb = w1 * w1 % p
    g = gauss3(p, wb)
    cnt("I1 g^3 = -p pibar", abs(g**3 + p * pi.conjugate()) < 1e-6 * p**1.5)
    cnt("I1c g^3 = -p pi (control)", abs(g**3 + p * pi) < 1e-6 * p**1.5)
    cnt("I1b gbar/pibar = -(gbar/g)^2", abs(g.conjugate() / pi.conjugate() + (g.conjugate() / g) ** 2) < 1e-8)
    j = ((a + 1) // 3) % 3
    three = pow(3, (p - 1) // 3, p)  # (3/pi_1)_3 = omega^e with 3^((p-1)/3) = w1^e mod p
    e = [1, w1, w1 * w1 % p].index(three)
    cnt("I2 (3/pi_1)_3 = w^((a+1)/3)", e == j)
    cnt("I2c exponent -(a+1)/3 (control)", e == (-j) % 3)
    tab = {k: None for k in ()}

    def chi_exp(x):  # chi(x)=(x/pibar_1)_3 = w^(-e), x^((p-1)/3) = w1^e
        return -[1, w1, wb][0:3].index(pow(x % p, (p - 1) // 3, p)) if False else None

    def chi_e(x):
        return (-[1, w1, wb].index(pow(x % p, (p - 1) // 3, p))) % 3

    a_A, m_A, n_A = nA(p, b, True)
    cnt("I3 chi(n_a) = 1", chi_e(n_A) == 0)
    cnt("I3c chi(n_a)=chi(3) (control)", chi_e(n_A) == chi_e(3))
    for jj in (1, -1, 2, -2, 4, -4):
        b1 = b + 2 * p * p * jj
        if b1 % 3 == 0:
            continue
        a1 = (b1 * b1 + 3) // (4 * p * p)
        if a1 % p == 0:
            continue
        _, m1, n1 = nA(p, b1, False)
        cnt("I3 chi(n_a') = chi(3)", chi_e(n1) == chi_e(3) and m1 % 3 == 0 and n1 % 3 == 1)
        cnt("I3c chi(n_a') = 1 (control)", chi_e(n1) == 0)
for k, (x, n) in C.items():
    print(f"{k}: {x}/{n}")
sys.stdout.flush()
C.clear()

# ---- Lemma 6.4 at tau_b, all p < --sample
for p in primes(args.sample):
    a, b_, w1, b = pick_b(p)
    pi = -(a + b_ * W)
    z1 = mp.mpc(-b / mp.mpf(2), mp.sqrt(3) / 2)
    q = complex(eta(z1 / p**2) / eta(z1))
    s = (-1) ** ((p - 1) // 6)
    cnt("II1 eta(tau_b/p^2)/eta(tau_b) = (-1)^((p-1)/6) pibar_1", abs(q - s * pi.conjugate()) < 1e-8)
    cnt("II1c pi_1 instead of pibar_1 (control)", abs(q - s * pi) < 1e-8)
for k, (x, n) in C.items():
    print(f"{k}: {x}/{n}")
sys.stdout.flush()
C.clear()

# ---- G1, G2 per r (sampled r), all p < --sample
random.seed(7)
for p in primes(args.sample):
    a, b_, w1, b = pick_b(p)
    tab = chi_table(p, w1)
    a_A, m_A, n_A = nA(p, b, True)
    ks = random.sample(range(1, p), 3)

    def thp(k, u, v, E):
        return theta(p, next(x for x in range(k, 6 * p, p) if x % 6 == 1), u, v, E) / theta(p, 0, u, v, E)

    for k in ks:
        lhs = thp(k, -b, 1, a_A)  # f_r(tau_b/a)
        rhs = thp(k * n_A % p, -b, 1, 1)  # f_{n_a r}(tau_b)
        wrong = thp(k * 2 * n_A % p, -b, 1, 1)
        cnt("G1 f_r(tau_b/a) = f_{n_a r}(tau_b)", abs(lhs - rhs) < 1e-7)
        if wrong is not None:
            cnt("G1c index 2 n_a r instead of n_a r (control)", abs(lhs - wrong) < 1e-7)
    for jj in (1, -1, 2, -2):
        b1 = b + 2 * p * p * jj
        if b1 % 3 == 0:
            continue
        a1 = (b1 * b1 + 3) // (4 * p * p)
        if a1 % p == 0:
            continue
        _, m1, n1 = nA(p, b1, False)
        for k in ks[:2]:
            lhs = thp(k, -3 * b1, 3, a1)  # F_r(tau_{A'}) = f_r(3 tau_b1/a')
            rhs = thp(k * n1 % p, -3 * b1, 3, 1)  # F_{n_a' r}(tau_b1)
            wrong = thp(k * 2 * n1 % p, -3 * b1, 3, 1)
            cnt("G2 F_r(tau_A') = F_{n_a' r}(tau_b1)", abs(lhs - rhs) < 1e-7)
            if wrong is not None:
                cnt("G2c index 2 n_a' r (control)", abs(lhs - wrong) < 1e-7)
for k, (x, n) in C.items():
    print(f"{k}: {x}/{n}")
sys.stdout.flush()
C.clear()

# ---- global: (E1), R_A = R_p, R^# = chi(3) R_p, (B), full sums, p < --full
for p in primes(args.full):
    a, b_, w1, b = pick_b(p)
    pi = -(a + b_ * W)
    wb = w1 * w1 % p
    g = gauss3(p, wb)
    tab = chi_table(p, w1)
    a_A, m_A, n_A = nA(p, b, True)
    Rp = Rsum(p, tab, -b, 1, 1)
    Rs = Rsum(p, tab, -3 * b, 3, 1)
    RA = Rsum(p, tab, -b, 1, a_A)
    if abs(Rp) < 1e-9 and abs(RA) < 1e-9:
        cnt("zero cases (R_p = 0)", True)
        continue
    chi3 = tab[3]
    cnt("(G1) R_A = R_p", abs(RA - Rp) < 1e-7 * max(1, abs(Rp)))
    cnt("(G1)c R_A = chi(3) R_p (control)", abs(RA - chi3 * Rp) < 1e-7 * max(1, abs(Rp)))
    cnt(
        "(E1) R^# = chibar(3) (pibar/gbar) conj(R_A)",
        abs(Rs - chi3.conjugate() * pi.conjugate() / g.conjugate() * RA.conjugate()) < 1e-7 * max(1, abs(Rs)),
    )
    cnt(
        "(E1)c with chi(3) (control)",
        abs(Rs - chi3 * pi.conjugate() / g.conjugate() * RA.conjugate()) < 1e-7 * max(1, abs(Rs)),
    )
    b1 = b + 2 * p * p * (1 if (b + 2 * p * p) % 3 else -1)
    a1 = (b1 * b1 + 3) // (4 * p * p)
    if a1 % p:
        RA1 = Rsum(p, tab, -3 * b1, 3, a1)
        cnt("(i) R(tau_A') = R_A (summed)", abs(RA1 - RA) < 1e-7 * max(1, abs(RA)))
        cnt("(i)c R(tau_A') = chi(3) R_A (control)", abs(RA1 - chi3 * RA) < 1e-7 * max(1, abs(RA)))
    cnt("(L4.13) R^# = chi(3) R_p", abs(Rs - chi3 * Rp) < 1e-7 * max(1, abs(Rs)))
    cnt(
        "(B) Rbar_p = chibar(3) (gbar/pibar) R_p",
        abs(Rp.conjugate() - chi3.conjugate() * g.conjugate() / pi.conjugate() * Rp) < 1e-7 * max(1, abs(Rp)),
    )
    cnt(
        "(B)c Rbar_p = chi(3) (gbar/pibar) R_p (control)",
        abs(Rp.conjugate() - chi3 * g.conjugate() / pi.conjugate() * Rp) < 1e-7 * max(1, abs(Rp)),
    )
for k, (x, n) in C.items():
    print(f"{k}: {x}/{n}")
