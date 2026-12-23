import numpy as np


def f2_solve(A, b):
    """a solution x of A x = b over F2, or None"""
    n, m = A.shape
    M = np.concatenate([A, b[:, None]], axis=1).astype(np.uint8)
    r = 0
    pivs = []
    for c in range(m):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0:
            continue
        p = piv[0] + r
        M[[r, p]] = M[[p, r]]
        rows = np.nonzero(M[:, c])[0]
        rows = rows[rows != r]
        M[rows] ^= M[r]
        pivs.append(c)
        r += 1
        if r == n:
            break
    if M[r:, m].any():
        return None
    x = np.zeros(m, dtype=np.uint8)
    for i, c in enumerate(pivs):
        x[c] = M[i, m]
    return x


