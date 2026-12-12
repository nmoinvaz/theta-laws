"""Step 1, the level: the annihilator of 1/p² on C/(Z + Z z_R) is (π_1²), and 6p² Λ = (2√−3 π_1²).
z_R = τ/(3p²), τ = (−b + √−3)/2, b odd, 3 | b, b ≡ 2 w2 + 1 mod p², w2 ≡ ω mod π_1². Λ = Z + Z z_R.
In the basis (1, ω), √−3 = 2ω + 1 and z_R = ((1 − b) + 2ω)/(6p²). Control: π̄_1."""

from fractions import Fraction as Fr
from base import isprime, setup
from hexagon import mul


def conj(z):
    return (z[0] - z[1], -z[1])  # conj(x+yw) = x + y w^2 = (x-y) - y w


def norm(z):
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def in_lambda(al, p, b):
    """is alpha/p^2 in Lambda?  alpha=(x,y) -> exact test"""
    x, y = al
    # alpha/p^2 = m + n z_R :  y/p^2 = 2n/(6p^2) -> n = 3y ; x/p^2 = m + n(1-b)/(6p^2)
    n = 3 * y
    mm = Fr(x, p * p) - Fr(n * (1 - b), 6 * p * p)
    return mm.denominator == 1


def lat_contains(gens, p, b):
    return all(in_lambda(g, p, b) for g in gens)


res = dict(n=0, ann=0, ann_ctl=0, box=0, box_ctl=0, idx=0, gen=0, gen_ctl=0)
for p in [q for q in range(19, 800, 6) if isprime(q) and q % 9 == 1] + [
    q for q in range(7, 200, 6) if isprime(q) and q % 9 != 1
]:
    S = setup(p)
    b = S["b"] if p % 9 == 1 else None
    if b is None:
        continue
    pi1 = S["pi1"]
    pi1b = conj(pi1)
    pi1sq, pibsq = mul(pi1, pi1), mul(pi1b, pi1b)
    res["n"] += 1

    # Ann = {x+yw : x = y(1-b)/2 mod p^2}; index p^2 in Z[w]. Contains pi1^2 Z[w]?  same index => equal
    def gens(a):
        return [a, mul(a, (0, 1))]

    ok = lat_contains(gens(pi1sq), p, b)
    ctl = lat_contains(gens(pibsq), p, b)
    res["ann"] += ok
    res["ann_ctl"] += ctl

    # brute force box: all (x,y) with |x|,|y| <= 40 in Ann are in pi1^2 Z[w]  (divisible exactly)
    def divisible(al, q):  # q | al in Z[w]
        qb = conj(q)
        w = mul(al, qb)
        n = norm(q)
        return w[0] % n == 0 and w[1] % n == 0

    bad = bad_c = 0
    cnt = 0
    if p < 120:
        R = 2 * p
        for x in range(-R, R + 1):
            for y in range(-R, R + 1):
                inl = in_lambda((x, y), p, b)
                bad += inl != divisible((x, y), pi1sq)
                bad_c += inl != divisible((x, y), pibsq)
                cnt += inl
        res["box_n"] = res.get("box_n", 0) + 1
        res["box"] += bad == 0
        res["box_ctl"] += bad_c == 0
    # 6p^2 Lambda = Z 6p^2 + Z(-b+sqrt-3) = Z 6p^2 + Z((1-b) + 2w): index in Z[w] is 12 p^2
    v1, v2 = (6 * p * p, 0), (1 - b, 2)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    res["idx"] += abs(det) == 12 * p * p
    # generator: mu = u*2*sqrt-3*pi1^2 for a unit u with both v1/mu, v2/mu integral
    s3 = (1, 2)
    base = mul((2, 0), mul(s3, pi1sq))
    found = None
    nunits = 0
    for u in [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]:
        mu = mul(u, base)
        mub = conj(mu)
        n = norm(mu)
        ok1 = all(mul(v, mub)[0] % n == 0 and mul(v, mub)[1] % n == 0 for v in (v1, v2))
        if ok1:
            found = (u, mu)
            nunits += 1
    res["six"] = res.get("six", 0) + (nunits == 6)
    res["gen"] += found is not None
    baseb = mul((2, 0), mul(s3, pibsq))
    res["gen_ctl"] += any(
        all(
            mul(v, conj(mul(u, baseb)))[0] % norm(baseb) == 0 and mul(v, conj(mul(u, baseb)))[1] % norm(baseb) == 0
            for v in (v1, v2)
        )
        for u in [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    )
    if res["n"] <= 6:
        print(p, "b", b, "pi1", pi1, "pi1^2", pi1sq, "unit u", found[0] if found else None, flush=True)
print(res)
print(f"Ann(1/p^2) = (pi1^2): {res['ann']} of {res['n']}; control pibar1^2: {res['ann_ctl']}")
print(
    f"box |x|,|y|<=2p brute force (p<120) agrees with (pi1^2): {res['box']} of {res['box_n']}; "
    f"control pibar1^2: {res['box_ctl']}"
)
print(
    f"index of 6p^2 Lambda in Z[w] is 12p^2: {res['idx']} of {res['n']}; generator 2 sqrt-3 pi1^2 up to unit: "
    f"{res['gen']} (all six unit multiples: {res['six']}); control pibar1: {res['gen_ctl']}"
)
