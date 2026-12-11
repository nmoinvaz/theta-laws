"""Shared setup for the checks in proofs/rosu: primes p = 1 mod 9, pi_1, Rosu's sums R_-, R_+ (chi = (./pibar_1)_3 and
(./pi_1)_3)."""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import isprime
from hexagon import W, primary
import cubic


def primes(lmax):
    return [p for p in range(19, lmax, 18) if isprime(p)]


def pi1(p):
    """pi_1 = -(a+b w) as complex, plus (a,b)"""
    a, b = primary(p)
    return -(a + b * W), a, b


def sums(p):
    a, b = primary(p)
    Rm, Rp, w1 = cubic.rosu(p, a, b)
    return Rm, Rp, w1


def gauss3(p, w):
    return cubic.gauss3(p, w)
