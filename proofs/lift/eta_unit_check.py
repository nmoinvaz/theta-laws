"""theta_3(2 tau)^24 = eta(2tau)^120 / (eta(tau)^48 eta(4tau)^48) = Delta(2tau)^5 / (Delta(tau)^2 Delta(4tau)^2), 80
q-coefficients.
So u^12 = Theta^24 is a quotient of discriminants of curves related by isogenies of degree 1, 2, 4: its value at an
ordinary
test object with good reduction at p > 2 is a p-adic unit. Control: exponent 5 -> 4."""

N = 80


def mul(A, B):
    out = [0] * N
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B[: N - i]):
                out[i + j] += x * y
    return out


def pw(A, e):
    out = [1] + [0] * (N - 1)
    for _ in range(e):
        out = mul(out, A)
    return out


def inv(A):
    out = [0] * N
    out[0] = 1
    for n in range(1, N):
        out[n] = -sum(A[k] * out[n - k] for k in range(1, n + 1))
    return out


def prodq(step):  # prod (1 - q^(step n))
    P = [1] + [0] * (N - 1)
    for n in range(1, N):
        if step * n >= N:
            break
        f = [0] * N
        f[0] = 1
        f[step * n] = -1
        P = mul(P, f)
    return P


def delta_over_q(step):  # prod (1-q^(step n))^24 ; Delta(step tau) = q^step * that
    return pw(prodq(step), 24)


th = [0] * N
for n in range(-12, 13):
    if n * n < N:
        th[n * n] += 1
lhs = pw(th, 24)
# eta(2t)^120/(eta(t)^48 eta(4t)^48): q-exponents (2*120 - 48 - 4*48)/24 = 0 ; product part
rhs = mul(pw(prodq(2), 120), inv(mul(pw(prodq(1), 48), pw(prodq(4), 48))))
ctrl = mul(pw(prodq(2), 96 + 0), inv(mul(pw(prodq(1), 48), pw(prodq(4), 48))))
print(
    "exponent of q:",
    (2 * 120 - 48 - 4 * 48) // 24,
    " identity holds:",
    lhs == rhs,
    " control (eta(2t)^96) holds:",
    lhs == ctrl,
)
