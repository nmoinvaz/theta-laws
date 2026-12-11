"""Step 3. Automorphy from z_R to w.  x1 = c w + d = w sqrt-3 pibar1^2 ; z_R = (alpha w + beta)/(c w + d), det 1.
Checks: (a) det=1, gamma w = z_R exactly (integers); (b) d^k eta(z_R)/eta(z_R) = x1^(2k) d^k eta(w)/eta(w), k<=6
(c) eta(z_R) = eps * x1^(1/2) eta(w): 24th root eps tabulated. Controls: x1 -> conj(x1); x1 -> sqrt-3 pi1^2."""
from base import *
from hexagon import mul
mp.mp.dps = 40
W_ = mp.e ** (2j * mp.pi / 3)

def conjz(z): return (z[0] - z[1], -z[1])
def norm(z): return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]

cnt = dict(n=0, det=0, pt=0, der=0, dern=0, dc1=0, dc2=0)
rows = []
for p in [q for q in range(19, 260, 18) if isprime(q)]:
    S = setup(p); b = S["b"]
    pi1 = S["pi1"]; pi1b = conjz(pi1)
    pb2 = mul(pi1b, pi1b)
    x1 = mul((0, 1), mul((1, 2), pb2))                  # w * sqrt-3 * pibar1^2, sqrt-3 = 1 + 2w
    c_, d_ = x1[1], x1[0]                               # x1 = d + c w
    mu = mul((1, 1), mul((2, 0), mul((1, 2), mul(pi1, pi1))))
    nmu = norm(mu)
    x2n = mul((1 - b, 2), conjz(mu))                    # (-b + sqrt-3) conj(mu), then / N(mu)
    assert x2n[0] % nmu == 0 and x2n[1] % nmu == 0
    x2 = (x2n[0] // nmu, x2n[1] // nmu)
    al, be = x2[1], x2[0]                               # x2 = beta + alpha w
    det = al * d_ - be * c_
    cnt["n"] += 1
    cnt["det"] += det == 1
    zR = (mp.mpf(-b) + mp.sqrt(3) * 1j) / (6 * p * p)
    gz = (al * W_ + be) / (c_ * W_ + d_)
    cnt["pt"] += abs(gz - zR) < mp.mpf(10) ** -30
    x1c = d_ + c_ * W_
    # derivatives
    K = 6
    vz = [eta_dk(zR, k) for k in range(K + 1)]
    vw = [eta_dk(W_, k) for k in range(K + 1)]
    ok = ok1 = ok2 = 0
    for k in range(0, K + 1):
        rz = dpow(vz, mp.mpf(1) / 2, k, zR) / vz[0]
        rw = dpow(vw, mp.mpf(1) / 2, k, W_) / vw[0]
        if abs(rw) < 1e-30 and abs(rz) < 1e-20 * 1:
            continue
        if abs(rw) < 1e-30:
            continue
        cnt["dern"] += 1
        cnt["der"] += abs(rz / (x1c ** (2 * k) * rw) - 1) < 1e-20
        if k > 0:
            cnt["dc1"] += abs(rz / (mp.conj(x1c) ** (2 * k) * rw) - 1) < 1e-20
            cnt["dcn"] = cnt.get("dcn", 0) + 1
        x1w = mul((1, 2), mul(pi1, pi1))
        if k > 0:
            cnt["dc2"] += abs(rz / ((x1w[0] + x1w[1] * W_) ** (2 * k) * rw) - 1) < 1e-20
    # multiplier eps = eta(z_R)/(sqrt(x1) eta(w)), principal sqrt
    e = vz[0] / (mp.sqrt(x1c) * vw[0])
    ang = mp.arg(e) / (2 * mp.pi) * 24
    rows.append((p, (c_, d_, al, be), mp.nstr(abs(e), 8), mp.nstr(ang, 10)))
    print(p, (c_, d_, al, be), "|eps|", mp.nstr(abs(e), 8), "24*arg/2pi", mp.nstr(ang, 10), flush=True)
print(cnt)
