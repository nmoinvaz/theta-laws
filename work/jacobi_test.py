import cmath, math, sys
from fractions import Fraction
from sympy import factorint, divisors, jacobi_symbol, mobius, divisor_sigma
from sympy.ntheory import legendre_symbol

def kron(D, n):
    from sympy.ntheory.residue_ntheory import jacobi_symbol
    if n == 0: return 1 if abs(D) == 1 else 0
    r = 1
    for p, e in factorint(abs(n)).items():
        if p == 2:
            v = 0 if D % 2 == 0 else (1 if D % 8 in (1, 7) else -1)
        else:
            v = jacobi_symbol(D % p, p) if D % p else 0
        r *= v ** e
    return r

def B3(x): return x**3 - Fraction(3, 2) * x**2 + Fraction(1, 2) * x

def fund(N):
    # N>0, -N = D0 f^2, D0 fundamental
    D = -N
    f = 1
    for p, e in factorint(N).items():
        f *= p ** (e // 2)
    D0 = D // (f * f)
    while D0 % 4 not in (0, 1):
        # remove squares
        pass
    return D0, f

def disc_split(N):
    # largest f with -N/f^2 a discriminant
    best = None
    for f in divisors(math.isqrt(N)):
        if N % (f * f) == 0 and (-N // (f * f)) % 4 in (0, 1):
            best = f if best is None else max(best, f)
    return -N // (best * best), best

def isfund(D):
    for p, e in factorint(abs(D)).items():
        if p == 2:
            if D % 16 in (4, 8, 12) and False: pass
    return None

def Hcohen3(N):
    """H(3,N) = L(-2, chi_D) sum_{d|f} mu(d) chi_D(d) d^2 sigma_5(f/d) for -N = D f^2 with D fundamental"""
    if N == 0: return Fraction(-1, 252)
    if (-N) % 4 not in (0, 1): return Fraction(0)
    sq, t = 1, 1
    for pp, e in factorint(N).items():
        sq *= pp ** (e % 2); t *= pp ** (e // 2)
    if sq % 4 == 3:
        D, f = -sq, t
    else:
        D, f = -4 * sq, t // 2
    a = abs(D)
    Bchi = Fraction(a)**2 * sum(kron(D, x) * B3(Fraction(x, a)) for x in range(1, a + 1))
    L = -Bchi / 3
    s = sum(int(mobius(dd)) * kron(D, dd) * dd**2 * int(divisor_sigma(f // dd, 5)) for dd in divisors(f))
    return L * s

def coeffs_V(Nidx, M):
    """c(n,r) of E41 | V_N, as dict function"""
    def c1(n, r): return Hcohen3(4 * n - r * r)
    def c(n, r):
        g = math.gcd(math.gcd(n, r), Nidx)
        return sum(a**3 * c1(Nidx * n // (a * a), r // a) for a in divisors(g) if n % a == 0)
    return c

def Hseries(Nidx, M):
    c = coeffs_V(Nidx, M)
    out = [Fraction(0)] * (M + 1)
    for m in range(0, M + 1):
        tot = Fraction(0)
        for mu in range(2 * Nidx):
            if (mu * mu + m) % (4 * Nidx) == 0:
                n = (mu * mu + m) // (4 * Nidx)
                tot += c(n, mu)
        out[m] = tot
    return out

def vtheta(a, b, c, d, tau, th):
    """multiplier: theta(g tau) / ((c tau + d)^(1/2) theta(tau)), numerically"""
    gt = (a * tau + b) / (c * tau + d)
    return th(gt) / (cmath.sqrt(c * tau + d) * th(tau))

def th(t): return sum(cmath.exp(2j * math.pi * n * n * t) for n in range(-60, 61))

def evalH(coef, tau):
    return sum(float(x) * cmath.exp(2j * math.pi * m * tau) for m, x in enumerate(coef))

if __name__ == '__main__':
    Nidx = int(sys.argv[1]); M = int(sys.argv[2]); k = 4
    coef = Hseries(Nidx, M)
    print('first coefficients', [str(x) for x in coef[:12]])
    c4 = 4 * Nidx
    for delta in (1, 5, 7, 11):
        for sgn in (1,):
            # find a,b with a*delta - b*c4 = 1
            if math.gcd(delta, c4) != 1: continue
            a = pow(delta, -1, c4); b = (a * delta - 1) // c4
            tau = complex(-delta / c4, 1 / c4)
            gt = (a * tau + b) / (c4 * tau + delta)
            r = evalH(coef, gt) / (cmath.sqrt(c4 * tau + delta) ** (2 * k - 1) * evalH(coef, tau))
            v = vtheta(a, b, c4, delta, tau, th)
            print(f'N={Nidx} delta={delta}: ratio H(g tau)/((c tau+d)^(7/2) H(tau)) = {r:.8f}; v_theta = {v:.6f}; v_theta^-1 = {1/v:.6f}')
