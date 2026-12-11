"""Step 3: automorphy from tau_n to tau_np.
tau_n = (b+i)/(2n^2), tau_np = (b+i)/(2n^2p^2), pi_p = x+yi primary | b - i (same b mod 2n^2p^2 for both).
gamma = [[a, beta],[c, d]] with  c = e*4n^2*x*y,  d = e*(x^2 - y^2 - 2 b x y),  a = e*(x^2 - y^2 + 2 b x y)/p^2,
beta = -e*x*y*(b^2+1)/(n^2 p^2),  e = +-1:   gamma tau_n = tau_np,  c tau_n + d = e pi_p^2, det 1, 4n^2 | c.
Checks (exact): integrality, det, 4n^2|c, (d/n) = 1, gamma tau_n = tau_np  (exact arithmetic in Q(i)).
Checks (numeric, 40 digits): theta_0(tau_np) = pi_np theta_0(tau_n)/pi_n [law (2)] and
  d^m theta_n(tau_np) = pi_p^(4m+1) d^m theta_n(tau_n),      m = 0..M        (odd)
  d^m theta_n(w_np)   = (2/p) pi_p^(4m+1) d^m theta_n(w_n),  w = tau + 1/2     (even)
Controls: conj(pi_p) for pi_p; -pi_p (other branch of the square root); (d/n) replaced by -1."""

from fractions import Fraction
import mpmath as mp
from base import bs, jacobi, piof

mp.mp.dps = 45
M = 3


def tau_exact(b, den):
    return (Fraction(b, den), Fraction(1, den))  # (re, im) of (b+i)/den


def dth(n, tau, mmax, shift=False):
    """[d^m theta_n(tau)]_{m<=mmax}, theta_n = sum_k (k/n) q^(k^2); weight 1/2 raising operator; shift: tau -> tau + 1/2
    inside"""
    y = tau.imag
    K = int(mp.sqrt((mp.mp.dps * 2.4 + 20) / (2 * mp.pi * y))) + 5
    D = [mp.mpc(0)] * (mmax + 1)
    for k in range(1, K):
        c = jacobi(k, n)
        if c == 0:
            continue
        t = 2 * c * mp.exp(2j * mp.pi * k * k * tau)
        for j in range(mmax + 1):
            D[j] += t
            t *= k * k
    if n == 1:
        D = [d + (1 if j == 0 else 0) for j, d in enumerate(D)]
    out = []
    for m in range(mmax + 1):
        out.append(
            sum(
                (-1) ** (m - j)
                * mp.binomial(m, j)
                * mp.rf(mp.mpf(1) / 2 + j, m - j)
                * (4 * mp.pi * y) ** (j - m)
                * D[j]
                for j in range(m + 1)
            )
        )
    return out


def th0(tau):
    y = tau.imag
    K = int(mp.sqrt((mp.mp.dps * 2.4 + 20) / (2 * mp.pi * y))) + 5
    return 1 + 2 * sum(mp.exp(2j * mp.pi * k * k * tau) for k in range(1, K))


stats = dict(gam=0, gam_tot=0, th0=0, odd=0, odd_tot=0, odd_c1=0, odd_c2=0, odd_c3=0, ev=0, ev_tot=0, ev_c1=0, ev_c2=0)
for n, p in [(1, 5), (1, 13), (5, 13), (5, 17), (13, 5), (13, 17), (17, 5), (17, 13), (5, 29), (65, 5), (13, 29)]:
    N = n * p
    for b in bs(N * N):
        x, y = piof(b, p)
        xn = piof(b, n)
        pic = complex(x, y)
        for e in (1, -1):
            c = e * 4 * n * n * x * y
            d = e * (x * x - y * y - 2 * b * x * y)
            na, ra = divmod(e * (x * x - y * y + 2 * b * x * y), p * p)
            beta, rb = divmod(-e * x * y * (b * b + 1), n * n * p * p)
            stats["gam_tot"] += 1
            ok = ra == 0 and rb == 0 and na * d - beta * c == 1 and c % (4 * n * n) == 0
            # gamma tau_n = tau_np exactly: (a tau_n + beta) = tau_np (c tau_n + d), tau = (b + i)/den
            tn = (Fraction(b, 2 * n * n), Fraction(1, 2 * n * n))
            tnp = (Fraction(b, 2 * N * N), Fraction(1, 2 * N * N))

            def cm(u, v):
                return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

            lhs = (na * tn[0] + beta, na * tn[1])
            den = (c * tn[0] + d, c * tn[1])
            rhs = cm(tnp, den)
            ok = ok and lhs == rhs and (n == 1 or jacobi(d % n, n) == 1)
            # c tau_n + d = e pi_p^2
            ok = ok and den == (Fraction(e * (x * x - y * y)), Fraction(e * 2 * x * y))
            stats["gam"] += ok
        e = 1
        pn = mp.mpc(*piof(b, n))
        pp = mp.mpc(x, y)
        pN = mp.mpc(*piof(b, N))
        tn = mp.mpc(b, 1) / (2 * n * n)
        tnp = mp.mpc(b, 1) / (2 * N * N)
        stats["th0"] += abs(th0(tnp) / th0(tn) - pN / pn) < mp.mpf(10) ** -25
        for odd in (True, False):
            sh = mp.mpf(0) if odd else mp.mpf(1) / 2
            A = dth(n, tn + sh, M)
            B = dth(n, tnp + sh, M)
            fac = 1 if odd else (jacobi(2, p))
            key = "odd" if odd else "ev"
            for m in range(M + 1):
                sc = max(abs(A[m]), abs(B[m]))
                if sc < mp.mpf(10) ** -20:
                    continue
                stats[key + "_tot"] += 1
                tol = sc * mp.mpf(10) ** -20
                stats[key] += abs(B[m] - fac * pp ** (4 * m + 1) * A[m]) < tol
                stats[key + "_c1"] += abs(B[m] - fac * mp.conj(pp) ** (4 * m + 1) * A[m]) < tol
                if odd:
                    stats["odd_c2"] += abs(B[m] + pp ** (4 * m + 1) * A[m]) < tol
                if odd:
                    stats["odd_c3"] += abs(B[m] - pp ** (4 * m) * A[m]) < tol
                if not odd:
                    stats["ev_c2"] += abs(B[m] - pp ** (4 * m + 1) * A[m]) < tol  # without the (2/p)
    print(n, p, "done", flush=True)
s = stats
print(
    f"gamma exact (integral, det 1, 4n^2|c, (d/n)=1, gamma tau_n = tau_np, c tau_n+d = e pi_p^2): {s['gam']} of "
    f"{s['gam_tot']}"
)
print(f"law (2) at np and n:  theta_0(tau_np)/theta_0(tau_n) = pi_p : {s['th0']}")
print(
    f"odd  d^m theta_n(tau_np) = pi_p^(4m+1) d^m theta_n(tau_n), nonzero values: {s['odd']} of {s['odd_tot']};"
    f" controls conj {s['odd_c1']}, -pi_p {s['odd_c2']}, pi_p^(4m) {s['odd_c3']}"
)
print(
    f"even d^m theta_n(w_np) = (2/p) pi_p^(4m+1) d^m theta_n(w_n): {s['ev']} of {s['ev_tot']};"
    f" controls conj {s['ev_c1']}, no (2/p) {s['ev_c2']}"
)
