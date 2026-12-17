"""Lemma 11's hypothesis `schaefer` asks one corank of six Selmer matrices: t the line's t, a or a', and iso 0, 1.

lean/ThetaLaws/TwoAdic/Laws11.lean takes, as the hypothesis `schaefer` of `Lemma11Setting`, that dim Sel_(z₇) and
dim Sel_(z̄₇) are the coranks of `selmer_form` at the line's t and at t = a, a', each realized with its own t. Lean
proves that the a and a' matrices agree across iso by duality, and Model11.lean gives one prime where all six agree.
This script checks the six against the page's corank + 1 − δ at every bits and symbols with k ≤ 3 primes and at
random ones up to k = 7. Two controls: every other t (0, b, b', m, ℓ, ℓ') gives the same corank at k = 2, so t is a
choice of coordinates; and symbols that break reciprocity, c_ji = c_ij, make the six differ.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/schaefer7.py
"""

import itertools
import random

import redei7 as R


def sides():
    """each line of the page and its conjugate where ū ≠ u, with the line's t, s and borders"""
    for law, u, ub, k3, t, s, bd, dl in R.LAWS:
        for side, name in ((0, u), (1, ub))[:1 if u == ub else 2]:
            sw = (lambda x: R.G.SWAP[x]) if side else (lambda x: x)
            yield law, name, k3, sw(t), sw(s), [(sw(x), sw(y)) for x, y in bd], dl


def symbols(bits, free, recip=True):
    """c_ij free for i < j, c_ji from reciprocity c_ij + c_ji = a_i a_j + a'_i a'_j, or c_ji = c_ij"""
    k = len(bits)
    c = [[0] * k for _ in range(k)]
    for (i, j), x in zip(itertools.combinations(range(k), 2), free):
        c[i][j] = x
        c[j][i] = x ^ ((bits[i]["a0"] & bits[j]["a0"]) ^ (bits[i]["a1"] & bits[j]["a1"]) if recip else 0)
    return c


def every(k):
    """all bits and free symbols at k primes"""
    for flat in itertools.product((0, 1), repeat=4 * k):
        bits = [dict(zip(R.BASIS, flat[4 * i:4 * i + 4])) for i in range(k)]
        for free in itertools.product((0, 1), repeat=k * (k - 1) // 2):
            yield bits, free


def coranks(img, name, k3, S, ts, bits, c):
    return [R.nullity(R.selmer_form(R.UNITS[name], k3, t, S, img, iso), bits, c) for t in ts for iso in (0, 1)]


def six(img, instances):
    """instances and disagreements of the six coranks with the page's corank + 1 − δ"""
    n, bad = 0, []
    for bits, free in instances:
        c, S = symbols(bits, free), R.sums(bits)
        for law, name, k3, tt, ss, bb, dl in sides():
            if S[0] ^ S[2] != int(k3):
                continue
            want = R.nullity(R.page_form(tt, ss, bb, S), bits, c) + 1 - dl
            got = coranks(img, name, k3, S, (tt, "a0", "a1"), bits, c)
            n += 1
            if any(g != want for g in got):
                bad.append((law, name, S, len(bits), want, got))
    return n, bad


def main():
    img = R.images()
    for k in (1, 2, 3):
        n, bad = six(img, every(k))
        print(f"k = {k}, every bits and symbols: the six coranks equal corank R + 1 − δ at {n - len(bad)} of {n}")
        assert not bad, bad[:5]
    rng = random.Random(7)
    for k in (4, 5, 6, 7):
        draws = [([{x: rng.randint(0, 1) for x in R.BASIS} for _ in range(k)],
                  [rng.randint(0, 1) for _ in range(k * (k - 1) // 2)]) for _ in range(1500)]
        n, bad = six(img, draws)
        print(f"k = {k}, 1500 random bits and symbols: the six coranks equal corank R + 1 − δ at {n - len(bad)} of {n}")
        assert not bad, bad[:5]
    for t in ("zero", "b0", "b1", "m", "lz", "lzb"):
        n = same = 0
        for bits, free in every(2):
            c, S = symbols(bits, free), R.sums(bits)
            for law, name, k3, tt, ss, bb, dl in sides():
                if S[0] ^ S[2] == int(k3):
                    n += 1
                    same += coranks(img, name, k3, S, (t,), bits, c) == coranks(img, name, k3, S, ("a0",), bits, c)
        print(f"control, t = {t} at k = 2: the same coranks as t = a at {same} of {n}")
    for k in (2, 3):
        n = split = 0
        for bits, free in every(k):
            c, S = symbols(bits, free, recip=False), R.sums(bits)
            for law, name, k3, tt, ss, bb, dl in sides():
                if S[0] ^ S[2] == int(k3):
                    n += 1
                    split += len(set(coranks(img, name, k3, S, (tt, "a0", "a1"), bits, c))) > 1
        print(f"control, c_ji = c_ij at k = {k}: the six coranks differ at {split} of {n}")


if __name__ == "__main__":
    main()
