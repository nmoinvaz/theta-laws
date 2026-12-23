"""The finite steps of the proof of (190) at d = 11, 19, 43 and 67, in proofs/inert-190.md.

(190) at d has two parts: a combination of the weighted counts S_Q(q m) over the classes Q is a form g± of
Kohnen's plus space of weight 3/2 and level 4d², and √(dm) L(E^(−m), 1)/Ω = c± g±(m)². The steps:

  counts   Lemma 1 puts S_Q(q m) in M_3/2(Γ0(N₀), χ), N₀ the level of L₀ = {x : μ_Q(x) ≡ 0 mod d} ∩ qZ³. This
           checks χ = 1 at every residue mod N₀, and that the combination equals g± at every m up to the Sturm bound
           of Γ0(N₀), so everywhere.
  hecke    the part of S_3/2(4d²) where T(p²) = a_p(E) at the primes p ≤ P, and the part of M_2(2d²) where T(p) =
           a_p(E) at those p: only f(z) and f(2z), so by the Shimura lift every form in the first part has
           T(p²) = a_p(E) at every p ∤ 2d. g± and g±|U(4) lie in it, the second checked to the Sturm bound of
           Γ0(16d²).
  classes  by Waldspurger's Corollaire 2, √m L(E^(−m), 1)/g(m)² is constant on each class of m at 2 and d, with
           g = g± at squarefree m and g±|U(4) at m = 4n. One m in each of the 16 classes, with the left side exact
           from modular symbols, gives the constant.

At d ≥ 43 the plus space of level 4d² is out of reach of PARI's mfinit (step mftime). There counts proves that the
combination G± has N₀ and trivial character and, given its level 4d² (inert_190_level.py, proofs/inert-190.md "The
level 4d²"), that T(9) = a₃ and T(25) = a₅ on it, to the Sturm bound of Γ0(4d²); hecke does the weight 2 side by the
eigenspace of T(3) = a₃ and T(5) = a₅ in M_2(Γ0(2d²)), and the eigenform argument of proofs/inert-190.md replaces the
weight 3/2 computation. Step symbols checks the plus modular symbols against mfinit at d = 11 and 19.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 11 [--q 7]
       [--step counts|hecke|classes|mftime|symbols|u4] [--mem 14]
"""

import argparse
import math
import resource
import sys
import time
from fractions import Fraction

import cypari2
import numpy as np

from inert_weighted import (CURVES, EXPLICIT, counts, genus, genus_forms, gram, hecke, isotropic, kohnen,
                            legendre, on_class, points, unit_form)

AUX = {11: 7, 19: 3, 43: 7, 67: 7, 163: 7}
CONST = {11: {1: 4, -1: 2}, 19: {1: 4, -1: 2}, 43: {1: 4, -1: 8}, 67: {1: 4, -1: 2}, 163: {1: 4, -1: 8}}
HECKE_P = {43: (3, 5), 67: (3, 5), 163: (3, 5)}
GTOP = {163: 1600}

COMBOS = {
    43: {
        1: [
            ([[112, -28, -20], [-28, 136, 48], [-20, 48, 194]], (26, 15, 23), (1, 0, 0), Fraction(1, 2)),
            ([[106, -42, -26], [-42, 114, 46], [-26, 46, 266]], (20, 1, 17), (0, 0, 1), Fraction(-1, 1)),
            ([[106, -36, -48], [-36, 168, 52], [-48, 52, 184]], (20, 7, 38), (0, 1, 0), Fraction(-1, 2)),
            ([[104, -28, -16], [-28, 120, 44], [-16, 44, 234]], (18, 15, 27), (1, 0, 3), Fraction(1, 2)),
            ([[98, -38, -4], [-38, 106, -16], [-4, -16, 288]], (12, 5, 39), (1, 0, 0), Fraction(-1, 2)),
            ([[98, -8, -6], [-8, 120, 4], [-6, 4, 218]], (12, 35, 37), (1, 0, 0), Fraction(1, 1)),
            ([[82, -32, -20], [-32, 88, 12], [-20, 12, 416]], (39, 11, 23), (1, 0, 2), Fraction(-1, 2)),
            ([[80, -36, -20], [-36, 128, 52], [-20, 52, 306]], (37, 7, 23), (1, 0, 4), Fraction(-1, 2)),
            ([[50, -16, -24], [-16, 184, -68], [-24, -68, 328]], (7, 27, 19), (1, 1, 6), Fraction(-1, 2)),
            ([[48, -8, -12], [-8, 202, 88], [-12, 88, 304]], (5, 35, 31), (1, 0, 4), Fraction(1, 2)),
            ([[42, -18, -20], [-18, 106, -16], [-20, -16, 632]], (42, 25, 23), (1, 0, 0), Fraction(-1, 1)),
            ([[42, -14, -20], [-14, 234, 64], [-20, 64, 288]], (42, 29, 23), (1, 0, 0), Fraction(1, 2)),
            ([[34, -8, -6], [-8, 184, 52], [-6, 52, 426]], (34, 35, 37), (1, 0, 1), Fraction(1, 1)),
            ([[26, -2, -10], [-2, 106, 14], [-10, 14, 930]], (26, 41, 33), (1, 0, 4), Fraction(-1, 2)),
            ([[26, -6, -12], [-6, 266, 16], [-12, 16, 376]], (26, 37, 31), (0, 1, 0), Fraction(-1, 1)),
            ([[18, -6, -8], [-6, 346, 60], [-8, 60, 424]], (18, 37, 35), (1, 1, 3), Fraction(1, 2)),
            ([[8, -4, 0], [-4, 346, -86], [0, -86, 946]], (8, 39, 0), (1, 1, 1), Fraction(-1, 2)),
        ],
        -1: [
            ([[144, -44, -60], [-44, 152, 4], [-60, 4, 154]], (15, 42, 26), (0, 0, 1), Fraction(-1, 2)),
            ([[138, -32, -58], [-32, 152, -4], [-58, -4, 154]], (9, 11, 28), (0, 0, 1), Fraction(1, 4)),
            ([[138, -58, -8], [-58, 154, -44], [-8, -44, 160]], (9, 28, 35), (0, 1, 0), Fraction(1, 4)),
            ([[122, -30, -16], [-30, 154, -44], [-16, -44, 160]], (36, 13, 27), (0, 1, 0), Fraction(1, 2)),
            ([[122, -16, -42], [-16, 160, 76], [-42, 76, 178]], (36, 27, 1), (1, 1, 5), Fraction(1, 4)),
            ([[96, -32, -36], [-32, 154, -74], [-36, -74, 250]], (10, 11, 7), (0, 1, 0), Fraction(1, 4)),
            ([[96, -32, -4], [-32, 154, -56], [-4, -56, 208]], (10, 11, 39), (0, 1, 0), Fraction(1, 4)),
            ([[90, -10, -42], [-10, 154, 62], [-42, 62, 226]], (4, 33, 1), (0, 1, 0), Fraction(1, 4)),
            ([[90, -10, -12], [-10, 154, -56], [-12, -56, 208]], (4, 33, 31), (0, 1, 0), Fraction(-1, 2)),
            ([[74, -34, -26], [-34, 90, -2], [-26, -2, 474]], (31, 9, 17), (1, 3, 4), Fraction(1, 4)),
            ([[74, -10, -16], [-10, 178, 44], [-16, 44, 208]], (31, 33, 27), (1, 1, 2), Fraction(1, 4)),
            ([[74, -2, -16], [-2, 186, -60], [-16, -60, 208]], (31, 41, 27), (1, 1, 2), Fraction(-1, 4)),
            ([[64, -28, -12], [-28, 66, 16], [-12, 16, 744]], (21, 15, 31), (1, 0, 1), Fraction(-1, 2)),
            ([[64, -16, -28], [-16, 90, -36], [-28, -36, 496]], (21, 27, 15), (1, 0, 1), Fraction(-1, 2)),
            ([[64, -24, -12], [-24, 138, 26], [-12, 26, 314]], (21, 19, 31), (1, 1, 0), Fraction(-1, 4)),
            ([[64, -24, -4], [-24, 138, -20], [-4, -20, 312]], (21, 19, 39), (1, 1, 0), Fraction(1, 2)),
            ([[58, -8, -14], [-8, 96, -4], [-14, -4, 466]], (15, 35, 29), (1, 3, 1), Fraction(-1, 2)),
            ([[58, -26, -18], [-26, 154, 14], [-18, 14, 314]], (15, 17, 25), (0, 1, 0), Fraction(-1, 4)),
            ([[58, -26, -10], [-26, 154, 46], [-10, 46, 322]], (15, 17, 33), (0, 1, 0), Fraction(-1, 4)),
            ([[58, -12, -6], [-12, 216, -64], [-6, -64, 226]], (15, 31, 37), (1, 0, 2), Fraction(1, 2)),
            ([[56, -12, -16], [-12, 64, 28], [-16, 28, 754]], (13, 31, 27), (1, 0, 0), Fraction(1, 4)),
            ([[56, -16, -12], [-16, 66, 28], [-12, 28, 752]], (13, 27, 31), (1, 0, 0), Fraction(1, 4)),
            ([[40, -16, -12], [-16, 58, 22], [-12, 22, 1242]], (40, 27, 31), (1, 1, 6), Fraction(-1, 4)),
            ([[40, -8, -12], [-8, 122, 54], [-12, 54, 554]], (40, 35, 31), (1, 1, 1), Fraction(1, 4)),
            ([[40, -4, -8], [-4, 138, 18], [-8, 18, 466]], (40, 39, 35), (1, 0, 1), Fraction(-1, 2)),
            ([[24, -4, -4], [-4, 58, -28], [-4, -28, 1864]], (24, 39, 39), (1, 1, 5), Fraction(1, 4)),
            ([[24, -4, -4], [-4, 144, -28], [-4, -28, 746]], (24, 39, 39), (1, 0, 4), Fraction(-1, 2)),
            ([[24, -8, -4], [-8, 146, 30], [-4, 30, 746]], (24, 35, 39), (1, 0, 4), Fraction(-1, 4)),
            ([[16, -4, -4], [-4, 130, 44], [-4, 44, 1248]], (16, 39, 39), (1, 1, 4), Fraction(1, 4)),
            ([[16, -4, -8], [-4, 216, -84], [-8, -84, 778]], (16, 39, 35), (1, 1, 0), Fraction(1, 4)),
            ([[10, -2, -2], [-2, 138, -34], [-2, -34, 1858]], (10, 41, 41), (1, 0, 2), Fraction(-1, 4)),
            ([[10, -4, -4], [-4, 208, 36], [-4, 36, 1240]], (10, 39, 39), (1, 1, 0), Fraction(1, 2)),
            ([[10, -2, -4], [-2, 482, 104], [-4, 104, 552]], (10, 41, 39), (1, 1, 5), Fraction(1, 4)),
        ],
    },
    67: {
        1: [
            ([[186, -68, -6], [-68, 192, 80], [-6, 80, 346]], (52, 66, 61), (1, 1, 4), Fraction(1, 1)),
            ([[178, -72, -58], [-72, 264, -100], [-58, -100, 314]], (44, 62, 9), (1, 0, 5), Fraction(-1, 2)),
            ([[176, -36, -44], [-36, 184, 76], [-44, 76, 346]], (42, 31, 23), (1, 0, 1), Fraction(1, 2)),
            ([[168, -60, -80], [-60, 232, -48], [-80, -48, 338]], (34, 7, 54), (1, 0, 0), Fraction(-3, 2)),
            ([[154, -12, -22], [-12, 168, 40], [-22, 40, 386]], (20, 55, 45), (1, 0, 0), Fraction(-1, 2)),
            ([[154, -70, -8], [-70, 178, 28], [-8, 28, 432]], (20, 64, 59), (1, 0, 0), Fraction(1, 1)),
            ([[154, -54, -4], [-54, 186, -16], [-4, -16, 376]], (20, 13, 63), (1, 0, 0), Fraction(-1, 1)),
            ([[154, -66, -52], [-66, 258, -16], [-52, -16, 296]], (20, 1, 15), (1, 0, 0), Fraction(1, 1)),
            ([[154, -56, -74], [-56, 264, 100], [-74, 100, 314]], (20, 11, 60), (1, 0, 0), Fraction(-3, 2)),
            ([[152, -20, -8], [-20, 186, -6], [-8, -6, 346]], (18, 47, 59), (1, 0, 5), Fraction(1, 2)),
            ([[146, -8, -18], [-8, 184, 12], [-18, 12, 362]], (12, 59, 49), (1, 0, 5), Fraction(3, 2)),
            ([[146, -50, -30], [-50, 186, 58], [-30, 58, 410]], (12, 17, 37), (1, 0, 2), Fraction(-1, 1)),
            ([[136, -24, -12], [-24, 154, 10], [-12, 10, 474]], (2, 43, 55), (0, 1, 0), Fraction(-1, 2)),
            ([[136, -60, -8], [-60, 192, -28], [-8, -28, 434]], (2, 7, 59), (0, 0, 1), Fraction(-3, 2)),
            ([[136, -52, -64], [-52, 280, 56], [-64, 56, 306]], (2, 15, 3), (0, 1, 0), Fraction(-1, 1)),
            ([[130, -40, -2], [-40, 136, -20], [-2, -20, 602]], (63, 27, 65), (0, 0, 1), Fraction(-3, 2)),
            ([[130, -32, -44], [-32, 280, -84], [-44, -84, 320]], (63, 35, 23), (0, 1, 0), Fraction(-1, 2)),
            ([[128, -44, -36], [-44, 258, 4], [-36, 4, 320]], (61, 23, 31), (1, 2, 3), Fraction(1, 2)),
            ([[128, -52, -60], [-52, 264, 16], [-60, 16, 338]], (61, 15, 7), (1, 1, 3), Fraction(-1, 1)),
            ([[120, -4, -44], [-4, 152, 64], [-44, 64, 570]], (53, 63, 23), (1, 0, 1), Fraction(1, 1)),
            ([[120, -16, -4], [-16, 154, -62], [-4, -62, 554]], (53, 51, 63), (0, 1, 0), Fraction(-1, 2)),
            ([[112, -28, -52], [-28, 208, 80], [-52, 80, 474]], (45, 39, 15), (1, 0, 0), Fraction(-1, 1)),
            ([[98, -2, -14], [-2, 186, -38], [-14, -38, 538]], (31, 65, 53), (1, 0, 0), Fraction(-1, 1)),
            ([[98, -4, -24], [-4, 208, -92], [-24, -92, 520]], (31, 63, 43), (1, 0, 0), Fraction(1, 2)),
            ([[80, -16, -20], [-16, 298, 138], [-20, 138, 474]], (13, 51, 47), (1, 0, 4), Fraction(-1, 1)),
            ([[74, -26, -8], [-26, 154, 68], [-8, 68, 928]], (7, 41, 59), (0, 1, 0), Fraction(1, 2)),
            ([[74, -32, -10], [-32, 376, 84], [-10, 84, 378]], (7, 35, 57), (0, 0, 1), Fraction(3, 2)),
            ([[66, -28, -32], [-28, 288, -92], [-32, -92, 584]], (66, 39, 35), (1, 0, 6), Fraction(3, 2)),
            ([[66, -18, -8], [-18, 346, 124], [-8, 124, 472]], (66, 49, 59), (1, 1, 3), Fraction(1, 2)),
            ([[58, -2, -8], [-2, 74, 28], [-8, 28, 2256]], (58, 65, 59), (1, 0, 3), Fraction(-1, 1)),
            ([[58, -8, -16], [-8, 112, -44], [-16, -44, 1520]], (58, 59, 51), (0, 1, 0), Fraction(-3, 2)),
            ([[58, -26, -24], [-26, 178, 20], [-24, 20, 1008]], (58, 41, 43), (0, 0, 1), Fraction(1, 2)),
            ([[58, -14, -16], [-14, 410, 124], [-16, 124, 448]], (58, 53, 51), (0, 0, 1), Fraction(1, 2)),
            ([[50, -24, -20], [-24, 376, -44], [-20, -44, 544]], (50, 43, 47), (1, 1, 0), Fraction(1, 1)),
            ([[48, -8, -4], [-8, 314, -44], [-4, -44, 648]], (48, 59, 63), (1, 2, 1), Fraction(-1, 1)),
            ([[48, -12, -20], [-12, 472, -196], [-20, -196, 522]], (48, 55, 47), (1, 2, 4), Fraction(-1, 2)),
            ([[42, -6, -16], [-6, 154, -36], [-16, -36, 1512]], (42, 61, 51), (1, 0, 0), Fraction(1, 1)),
            ([[42, -14, -4], [-14, 362, -88], [-4, -88, 664]], (42, 53, 63), (1, 0, 0), Fraction(-1, 1)),
            ([[42, -2, -12], [-2, 434, 192], [-12, 192, 616]], (42, 65, 55), (1, 0, 0), Fraction(-1, 2)),
            ([[34, -12, -16], [-12, 288, 116], [-16, 116, 1048]], (34, 55, 51), (1, 0, 1), Fraction(-1, 1)),
            ([[34, -6, -8], [-6, 474, -172], [-8, -172, 664]], (34, 61, 59), (1, 0, 6), Fraction(1, 2)),
            ([[18, -6, -8], [-6, 538, 92], [-8, 92, 1016]], (18, 61, 59), (1, 0, 3), Fraction(1, 2)),
            ([[8, -4, -4], [-4, 538, -132], [-4, -132, 2280]], (8, 63, 63), (1, 0, 4), Fraction(-3, 4)),
        ],
        -1: [
            ([[224, -92, -16], [-92, 234, -70], [-16, -70, 250]], (23, 42, 51), (1, 0, 0), Fraction(1, 1)),
            ([[218, -62, -8], [-62, 234, 108], [-8, 108, 256]], (17, 5, 59), (1, 0, 5), Fraction(-1, 1)),
            ([[216, -56, -84], [-56, 218, -8], [-84, -8, 256]], (15, 11, 50), (1, 0, 3), Fraction(-3, 2)),
            ([[216, -24, -20], [-24, 226, -102], [-20, -102, 250]], (15, 43, 47), (1, 2, 1), Fraction(1, 1)),
            ([[216, -20, -84], [-20, 250, 112], [-84, 112, 256]], (15, 47, 50), (1, 0, 3), Fraction(-1, 2)),
            ([[202, -36, -74], [-36, 224, -16], [-74, -16, 250]], (1, 31, 60), (0, 1, 0), Fraction(1, 2)),
            ([[202, -10, -74], [-10, 234, 70], [-74, 70, 250]], (1, 57, 60), (1, 0, 5), Fraction(-3, 2)),
            ([[202, -10, -16], [-10, 234, -108], [-16, -108, 256]], (1, 57, 51), (1, 0, 2), Fraction(1, 2)),
            ([[202, -88, -28], [-88, 240, 52], [-28, 52, 248]], (1, 46, 39), (1, 1, 0), Fraction(-1, 2)),
            ([[202, -88, -16], [-88, 240, 68], [-16, 68, 256]], (1, 46, 51), (1, 0, 2), Fraction(1, 1)),
            ([[202, -28, -74], [-28, 248, -72], [-74, -72, 250]], (1, 39, 60), (1, 0, 5), Fraction(-1, 2)),
            ([[170, -6, -64], [-6, 202, 100], [-64, 100, 352]], (36, 61, 3), (1, 0, 3), Fraction(1, 2)),
            ([[170, -74, -4], [-74, 234, -96], [-4, -96, 328]], (36, 60, 63), (1, 0, 1), Fraction(-1, 1)),
            ([[170, -8, -12], [-8, 240, 92], [-12, 92, 272]], (36, 59, 55), (1, 1, 1), Fraction(-3, 2)),
            ([[170, -42, -22], [-42, 250, -86], [-22, -86, 274]], (36, 25, 45), (1, 1, 0), Fraction(-3, 2)),
            ([[160, -48, -68], [-48, 202, -60], [-68, -60, 384]], (26, 19, 66), (1, 1, 0), Fraction(1, 2)),
            ([[160, -48, -28], [-48, 202, -72], [-28, -72, 360]], (26, 19, 39), (1, 1, 0), Fraction(1, 1)),
            ([[160, -24, -20], [-24, 218, -64], [-20, -64, 304]], (26, 43, 47), (1, 0, 5), Fraction(-1, 1)),
            ([[160, -56, -20], [-56, 234, -60], [-20, -60, 304]], (26, 11, 47), (1, 0, 5), Fraction(-1, 2)),
            ([[144, -12, -56], [-12, 202, 94], [-56, 94, 394]], (10, 55, 11), (1, 1, 0), Fraction(-3, 2)),
            ([[144, -60, -56], [-60, 226, -66], [-56, -66, 394]], (10, 7, 11), (1, 2, 1), Fraction(1, 1)),
            ([[138, -14, -68], [-14, 250, 104], [-68, 104, 352]], (4, 53, 66), (1, 0, 2), Fraction(1, 1)),
            ([[138, -32, -22], [-32, 256, -92], [-22, -92, 322]], (4, 35, 45), (0, 0, 1), Fraction(1, 1)),
            ([[122, -22, -30], [-22, 250, -122], [-30, -122, 394]], (55, 45, 37), (1, 3, 0), Fraction(-1, 1)),
            ([[122, -22, -16], [-22, 250, 60], [-16, 60, 336]], (55, 45, 51), (0, 0, 1), Fraction(-1, 2)),
            ([[122, -14, -16], [-14, 274, -108], [-16, -108, 336]], (55, 53, 51), (0, 0, 1), Fraction(1, 2)),
            ([[114, -46, -30], [-46, 122, -2], [-30, -2, 826]], (47, 21, 37), (0, 0, 1), Fraction(-1, 1)),
            ([[106, -42, -52], [-42, 138, 56], [-52, 56, 784]], (39, 25, 15), (0, 0, 1), Fraction(-1, 2)),
            ([[106, -42, -38], [-42, 138, 10], [-38, 10, 762]], (39, 25, 29), (1, 2, 0), Fraction(-1, 2)),
            ([[106, -46, -36], [-46, 202, -40], [-36, -40, 528]], (39, 21, 31), (1, 1, 5), Fraction(-3, 2)),
            ([[106, -46, -6], [-46, 202, 38], [-6, 38, 506]], (39, 21, 61), (1, 1, 4), Fraction(1, 1)),
            ([[106, -48, -36], [-48, 224, -100], [-36, -100, 528]], (39, 19, 31), (0, 1, 0), Fraction(-1, 2)),
            ([[106, -48, -34], [-48, 224, -20], [-34, -20, 466]], (39, 19, 33), (0, 1, 0), Fraction(-1, 1)),
            ([[106, -10, -4], [-10, 274, 56], [-4, 56, 344]], (39, 57, 63), (1, 0, 3), Fraction(1, 1)),
            ([[106, -8, -30], [-8, 304, 68], [-30, 68, 322]], (39, 59, 37), (0, 0, 1), Fraction(-1, 2)),
            ([[106, -8, -26], [-8, 304, -84], [-26, -84, 330]], (39, 59, 41), (1, 1, 1), Fraction(-1, 1)),
            ([[106, -8, -4], [-8, 304, -116], [-4, -116, 344]], (39, 59, 63), (1, 0, 3), Fraction(3, 2)),
            ([[104, -8, -12], [-8, 114, -30], [-12, -30, 826]], (37, 59, 55), (0, 0, 1), Fraction(-1, 1)),
            ([[104, -16, -4], [-16, 322, 114], [-4, 114, 330]], (37, 51, 63), (0, 1, 0), Fraction(1, 1)),
            ([[96, -40, -4], [-40, 106, 24], [-4, 24, 1128]], (29, 27, 63), (1, 0, 2), Fraction(-3, 2)),
            ([[96, -32, -28], [-32, 234, 54], [-28, 54, 466]], (29, 35, 39), (1, 0, 2), Fraction(-1, 2)),
            ([[96, -32, -4], [-32, 234, 46], [-4, 46, 458]], (29, 35, 63), (1, 0, 1), Fraction(-1, 2)),
            ([[90, -8, -20], [-8, 96, -28], [-20, -28, 1136]], (23, 59, 47), (1, 1, 2), Fraction(1, 2)),
            ([[90, -28, -20], [-28, 104, 36], [-20, 36, 1136]], (23, 39, 47), (1, 1, 2), Fraction(-1, 1)),
            ([[90, -40, -32], [-40, 256, 44], [-32, 44, 464]], (23, 27, 35), (1, 0, 1), Fraction(-1, 1)),
            ([[90, -40, -22], [-40, 256, -20], [-22, -20, 458]], (23, 27, 45), (1, 0, 1), Fraction(-1, 2)),
            ([[90, -6, -16], [-6, 322, -124], [-16, -124, 384]], (23, 61, 51), (0, 1, 0), Fraction(1, 2)),
            ([[90, -24, -34], [-24, 328, -116], [-34, -116, 394]], (23, 43, 33), (1, 1, 4), Fraction(-3, 2)),
            ([[88, -12, -32], [-12, 160, -20], [-32, -20, 706]], (21, 55, 35), (1, 1, 0), Fraction(1, 1)),
            ([[88, -32, -12], [-32, 170, -20], [-12, -20, 696]], (21, 35, 55), (1, 1, 1), Fraction(-1, 1)),
            ([[88, -36, -24], [-36, 234, 22], [-24, 22, 506]], (21, 31, 43), (1, 0, 1), Fraction(1, 1)),
            ([[88, -36, -20], [-36, 234, -4], [-20, -4, 504]], (21, 31, 47), (0, 0, 1), Fraction(3, 2)),
            ([[82, -32, -38], [-32, 104, -44], [-38, -44, 1338]], (15, 35, 29), (1, 0, 1), Fraction(-1, 2)),
            ([[82, -4, -14], [-4, 144, -32], [-14, -32, 826]], (15, 63, 53), (0, 0, 1), Fraction(-3, 2)),
            ([[82, -2, -16], [-2, 170, 20], [-16, 20, 696]], (15, 65, 51), (1, 1, 1), Fraction(1, 1)),
            ([[64, -20, -24], [-20, 90, -26], [-24, -26, 1818]], (64, 47, 43), (1, 0, 1), Fraction(1, 2)),
            ([[64, -28, -24], [-28, 96, 44], [-24, 44, 1818]], (64, 39, 43), (1, 0, 1), Fraction(-1, 1)),
            ([[64, -16, -28], [-16, 138, -60], [-28, -60, 1168]], (64, 51, 39), (1, 0, 1), Fraction(-3, 2)),
            ([[64, -8, -20], [-8, 202, 36], [-20, 36, 760]], (64, 59, 47), (1, 0, 1), Fraction(-1, 2)),
            ([[64, -8, -4], [-8, 202, 34], [-4, 34, 754]], (64, 59, 63), (1, 0, 4), Fraction(-3, 2)),
            ([[64, -4, -24], [-4, 218, 102], [-24, 102, 746]], (64, 63, 43), (1, 1, 1), Fraction(-1, 1)),
            ([[64, -20, -24], [-20, 224, 108], [-24, 108, 746]], (64, 47, 43), (0, 1, 0), Fraction(-1, 2)),
            ([[56, -4, -12], [-4, 96, 20], [-12, 20, 1802]], (56, 63, 55), (1, 0, 0), Fraction(-3, 2)),
            ([[56, -24, -12], [-24, 106, -14], [-12, -14, 1802]], (56, 43, 55), (1, 0, 0), Fraction(1, 1)),
            ([[56, -8, -12], [-8, 250, -94], [-12, -94, 730]], (56, 59, 55), (1, 0, 0), Fraction(1, 2)),
            ([[56, -20, -12], [-20, 256, 100], [-12, 100, 730]], (56, 47, 55), (1, 0, 0), Fraction(1, 2)),
            ([[40, -8, -4], [-8, 82, -26], [-4, -26, 3002]], (40, 59, 63), (1, 0, 3), Fraction(-1, 2)),
            ([[40, -16, -12], [-16, 194, -22], [-12, -22, 1290]], (40, 51, 55), (1, 0, 2), Fraction(-1, 1)),
            ([[40, -12, -8], [-12, 218, -78], [-8, -78, 1154]], (40, 55, 59), (1, 1, 5), Fraction(1, 2)),
            ([[40, -12, -16], [-12, 352, 112], [-16, 112, 730]], (40, 55, 51), (1, 0, 4), Fraction(-3, 2)),
            ([[26, -12, -10], [-12, 88, -16], [-10, -16, 4498]], (26, 55, 57), (1, 1, 1), Fraction(-1, 2)),
            ([[26, -10, -10], [-10, 210, -58], [-10, -58, 1818]], (26, 57, 57), (0, 1, 0), Fraction(3, 2)),
            ([[26, -6, -4], [-6, 290, 104], [-4, 104, 1320]], (26, 61, 63), (1, 2, 0), Fraction(1, 2)),
            ([[26, -2, -12], [-2, 330, 104], [-12, 104, 1160]], (26, 65, 55), (1, 0, 1), Fraction(-1, 2)),
            ([[26, -8, -6], [-8, 456, -60], [-6, -60, 826]], (26, 59, 61), (0, 0, 1), Fraction(1, 1)),
            ([[24, -4, -4], [-4, 90, -44], [-4, -44, 4512]], (24, 63, 63), (1, 0, 4), Fraction(1, 1)),
            ([[24, -4, -8], [-4, 224, -88], [-8, -88, 1834]], (24, 63, 59), (0, 1, 0), Fraction(-1, 1)),
            ([[24, -8, -4], [-8, 226, -88], [-4, -88, 1832]], (24, 59, 63), (1, 0, 1), Fraction(1, 2)),
            ([[16, -4, -4], [-4, 202, 68], [-4, 68, 3016]], (16, 63, 63), (1, 0, 1), Fraction(-1, 1)),
            ([[16, -4, -4], [-4, 336, 68], [-4, 68, 1810]], (16, 63, 63), (0, 1, 0), Fraction(1, 2)),
            ([[16, -4, -4], [-4, 738, -200], [-4, -200, 872]], (16, 63, 63), (1, 0, 3), Fraction(1, 2)),
            ([[10, -4, -4], [-4, 216, -52], [-4, -52, 4504]], (10, 63, 63), (1, 0, 6), Fraction(1, 2)),
            ([[10, -2, -2], [-2, 322, 54], [-2, 54, 3002]], (10, 65, 65), (0, 1, 0), Fraction(1, 1)),
            ([[10, -4, -4], [-4, 752, -52], [-4, -52, 1288]], (10, 63, 63), (0, 0, 1), Fraction(-3, 2)),
            ([[10, -2, -4], [-2, 858, 376], [-4, 376, 1288]], (10, 65, 63), (0, 0, 1), Fraction(1, 1)),
        ],
    },
}


def combos_for(pari, d):
    if d not in COMBOS:
        from inert_sha import genus_combination
        out, _ = genus_combination(pari, d, AUX[d], GTOP[d])
        COMBOS[d] = {cls: rows for cls, (rows, _) in out.items()}
    return COMBOS[d]


def peak_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss >> 20 if sys.platform == "darwin" else rss >> 10


def done(name, t0):
    print(f"  [{name}: {time.time() - t0:.0f} s, peak memory {peak_mb()} MB]", flush=True)


def jacobi(a, n):
    """(a/n) for odd n > 0"""
    a, r = a % n, 1
    while a:
        while a % 2 == 0:
            a //= 2
            r *= -1 if n % 8 in (3, 5) else 1
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0



def level(pari, G):
    """least N with N G⁻¹ integral and even on the diagonal"""
    inv = gram(pari, G) ** -1
    den = int(pari.denominator(inv))
    return next(N for N in range(den, 100 * den, den) if all(int(N * inv[i, i]) % 2 == 0 for i in range(3)))


def sublattice(pari, G, mu, d, q):
    """Gram matrix of {x : μ·x ≡ 0 mod d} ∩ qZ³"""
    k = next(i for i in range(3) if mu[i] % d)
    gens = [[q * d if i == j else 0 for j in range(3)] for i in range(3)]
    for j in range(3):
        if j != k:
            v = [0, 0, 0]
            v[j], v[k] = q, (-mu[j] * pow(mu[k], -1, d) * q) % (q * d)
            gens.append(v)
    B = pari.mathnf(pari.matrix(3, len(gens), [gens[c][r] for r in range(3) for c in range(len(gens))]))
    G0 = pari.mattranspose(B) * gram(pari, G) * B
    return [[int(G0[i, j]) for j in range(3)] for i in range(3)]


def sturm(N):
    """(3/2)/12 times the index of Γ0(N)"""
    index = N * math.prod(Fraction(p + 1, p) for p in range(2, N + 1) if N % p == 0 and all(p % j for j in range(2, p)))
    return int(Fraction(3, 2) / 12 * index)


def solved(pari, d, q):
    """the combination of the classes of level 4d² that gives g± at the auxiliary prime q, from the first counts"""
    cl = genus(pari, d)
    t0 = 6 * len(cl) + 40
    data = []
    for G in cl:
        mu, v = unit_form(G, d), isotropic(G, q)
        S = counts(points(pari, G, q * t0), G, d, mu, q, v, t0)
        if S.any():
            data.append((G, mu, v, S))
    g = kohnen(pari, d, CURVES[d], t0)
    print(f"  {len(cl)} classes, {len(data)} with nonzero counts to m = {t0}", flush=True)
    out = {}
    for cls in (1, -1):
        A = pari.matrix(t0, len(data) + 1, [int(row[3][m]) for m in range(1, t0 + 1)
                                            for row in data + [(None, None, None, g[cls])]])
        ker = pari.matker(A)
        sol = next(ker[j] for j in range(len(ker)) if ker[j][len(data)] != 0)
        coef = [Fraction(str(-sol[i] / sol[len(data)])) for i in range(len(data))]
        out[cls] = [(G, mu, v, c) for (G, mu, v, _), c in zip(data, coef) if c]
    return out


def fixed_g(d, q, rows, X, direct=None, pari=None):
    """the combination rows of (G, μ, v, c) of the counts S(qm), m ≤ X, from the split counts of inert_sha.py; with
    direct = M, also whether each form's split counts equal its direct counts to m = M"""
    from inert_sha import arrange, fast_counts
    den = math.lcm(*[c.denominator for *_, c in rows])
    total, first, same = np.zeros(X + 1, dtype=np.int64), None, True
    for G, mu, v, c in rows:
        S = fast_counts(*arrange(G, mu, v, d, q), d, q, X)
        if direct:
            ref = counts(points(pari, G, q * direct), G, d, mu, q, v, direct)
            same &= all(int(S[n]) == int(ref[n]) for n in range(direct + 1))
        first = S.copy() * den if first is None else first
        total += S * int(c * den)
    assert np.all(total % den == 0) and np.all(first % den == 0)
    return total // den, first // den, same


def character_trivial(pari, G_list, N0, d, q):
    """(2 det A / δ)(δ/d)(δ/q)(q/δ) = 1 at every δ prime to N₀, for each determinant among the forms"""
    ok = True
    for det in {int(pari.matdet(gram(pari, G))) for G in G_list}:
        ok &= all(jacobi(2 * det, a) * legendre(a, d) * legendre(a, q) * jacobi(q, a) == 1
                  for a in range(1, N0) if math.gcd(a, N0) == 1)
    return ok


def step_counts_fixed(pari, d, q):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    Et = pari.ellinit(pari.elltwist(E, -q))
    lq = float(pari.ellL1(Et)) if int(pari.ellrootno(Et)) == 1 else 0.0
    print(f"counts: d = {d}, auxiliary prime q = {q}, L(E^(−{q}), 1) = {lq:.6f}", flush=True)
    assert lq > 1e-6 and q % 4 == 3
    combos = combos_for(pari, d)
    top1 = sturm(4 * d * d) + 1
    t1 = time.time()
    _, _, ref, _ = genus_forms(pari, d, q, top1)
    print(f"  g± of inert_weighted.py to m = {top1}, from all the classes of the genus: {time.time() - t1:.0f} s",
          flush=True)
    for cls in (1, -1):
        rows = combos[cls]
        g1, _, _ = fixed_g(d, q, rows, top1)
        same = all(int(g1[m]) == int(ref[cls][m]) for m in range(top1 + 1))
        assert same
        N0 = math.lcm(*[level(pari, sublattice(pari, G, mu, d, q)) for G, mu, v, _ in rows])
        chi = character_trivial(pari, [G for G, *_ in rows], N0, d, q)
        assert chi
        top = sturm(4 * d * d) + 1
        ps = HECKE_P[d]
        X = max(p * p for p in ps) * top
        g, first, direct = fixed_g(d, q, rows, X, 300, pari)
        assert direct
        assert not any(g[n] for n in range(1, X + 1) if not on_class(n, d, cls))
        res = {}
        for p in ps:
            ap, lim = int(pari.ellap(E, p)), X // (p * p)
            assert lim > top - 1
            ok = all(h == ap * int(g[n]) for n, h in enumerate(hecke(g, p, lim)))
            bad_c = hecke(g + first, p, top)
            bad_c = all(h == ap * int(g[n] + first[n]) for n, h in enumerate(bad_c))
            bad_a = all(h == (ap + 2) * int(g[n]) for n, h in enumerate(hecke(g, p, top)))
            assert ok and not bad_c and not bad_a
            res[p] = (lim, bad_c, bad_a)
        print(f"  class {cls:+d}: g = combination of {len(rows)} classes, equal to g± of inert_weighted.py to m = "
              f"{top1}: {same}; each form's split counts equal its direct counts to m = 300: {direct}; N₀ = {N0} = "
              f"{pari.factor(N0)}; character trivial at every residue: {chi}; supported on the class to m = {X}",
              flush=True)
        print("    T(p²) g = a_p g to m = " + ", ".join(f"{lim} at p = {p}" for p, (lim, *_) in res.items())
              + f", past the Sturm bound {sturm(4 * d * d)} of Γ0({4 * d * d}); controls, T(p²) = a_p g with one "
              "coefficient raised by 1, and "
              "T(p²) = (a_p + 2) g, hold at " + ", ".join(f"p = {p}: {b}, {a}" for p, (_, b, a) in res.items()),
              flush=True)
        g4 = fixed_g(d, q, rows, 4 * X)[0][::4]
        u4 = {p: all(h == int(pari.ellap(E, p)) * int(g4[n]) for n, h in enumerate(hecke(g4, p, X // (p * p))))
              for p in ps}
        u4_bad = {p: all(h == (int(pari.ellap(E, p)) + 2) * int(g4[n]) for n, h in enumerate(hecke(g4, p, top)))
                  for p in ps}
        assert all(u4.values()) and not any(u4_bad.values())
        print(f"    g|U(4) (n ↦ g(4n)) has T(p²) = a_p at p = {', '.join(map(str, ps))} to the same bounds: "
              f"{all(u4.values())}; control, (a_p + 2): {any(u4_bad.values())}", flush=True)
        print(f"    coefficients {[str(c) for *_, c in rows]}", flush=True)
        a7, lim7 = int(pari.ellap(E, 7)), X // 49
        ev = all(h == a7 * int(g[n]) for n, h in enumerate(hecke(g, 7, lim7)))
        assert ev
        print(f"    consequence of the level 4d², where T(7²) is an operator: g(49n) + (−n/7) g(n) + 7 g(n/49) = a₇ "
              f"g(n) at every n ≤ {lim7}: {ev}", flush=True)
    done("counts", t0)


def step_counts(pari, d, q):
    if d >= 43 and q == AUX[d]:
        return step_counts_fixed(pari, d, q)
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    Et = pari.ellinit(pari.elltwist(E, -q))
    lq = float(pari.ellL1(Et)) if int(pari.ellrootno(Et)) == 1 else 0.0
    print(f"counts: d = {d}, auxiliary prime q = {q}, L(E^(−{q}), 1) = {lq:.6f}", flush=True)
    assert lq > 1e-6 and q % 4 == 3
    if d in EXPLICIT and EXPLICIT[d]["q"] == q:
        print("  the forms of inert-2.md", flush=True)
        combos = EXPLICIT[d]["forms"]
    else:
        combos = solved(pari, d, q)
    for cls in (1, -1):
        used = [((G, mu, v, None), c) for G, mu, v, c in combos[cls]]
        N0 = math.lcm(*[level(pari, sublattice(pari, G, mu, d, q)) for (G, mu, v, _), _ in used])
        chi_ok = character_trivial(pari, [G for (G, *_), _ in used], N0, d, q)
        top = sturm(N0) + 1
        total = np.zeros(top + 1, dtype=object)
        for (G, mu, v, _), c in used:
            S = counts(points(pari, G, q * top), G, d, mu, q, v, top)
            total = total + np.array([c * int(x) for x in S], dtype=object)
        gt = kohnen(pari, d, CURVES[d], top)[cls]
        same = all(total[m] == int(gt[m]) for m in range(top + 1))
        print(f"  class {cls:+d}: g = combination of {len(used)} classes; N₀ = {N0} = {pari.factor(N0)}; character "
              f"trivial at every residue: {chi_ok}; equal to g at every m ≤ {top}, past the Sturm bound "
              f"{sturm(N0)}: {same}", flush=True)
        print(f"    coefficients {[str(c) for _, c in used]}", flush=True)
    done("counts", t0)


def cusps_of(N):
    """the cusps of Γ0(N), as pairs (c, class of a mod gcd(c, N/c))"""
    return [(c, a) for c in range(1, N + 1) if N % c == 0 for a in range(1, math.gcd(c, N // c) + 1)
            if math.gcd(a, math.gcd(c, N // c)) == 1]


def weight2_symbols(pari, d, ps):
    """dimension of the common eigenspace T(p) = a_p(E), and = a_p(E) + 2, at p in ps on the plus modular symbols of
    Γ0(2d²), by the rank mod a prime of the stacked Hecke matrices, which bounds the dimension over Q from above"""
    E = pari.ellinit(CURVES[d])
    M = pari.msinit(2 * d * d, 2, 1)
    n = int(pari.msdim(M))
    ell = pari.Mod(1, 1000003)
    mats = [(pari.mshecke(M, p), int(pari.ellap(E, p))) for p in ps]
    assert all(pari.denominator(T) == 1 for T, _ in mats)
    out = []
    for shift in (0, 2):
        rows = [(T - (ap + shift) * pari.matid(n)) for T, ap in mats]
        stacked = pari.matconcat(pari.Col(rows)) if len(rows) > 1 else rows[0]
        out.append(n - int(pari.matrank(stacked * ell)))
    return n, out


def eisenstein_part(pari, d):
    """dimension of E_2(Γ0(2d²)) from mfinit, whether T(3) is invertible on it (a₃ = 0), and whether T(3) − 4, with
    4 = 1 + 3 the eigenvalue of the Eisenstein series, is singular"""
    N = 2 * d * d
    mf = pari.mfinit([N, 2], 3)
    T = pari.mfheckemat(mf, 3)
    n = int(pari.mfdim(mf))
    return n, int(pari.matdet(T)) != 0, int(pari.matdet(T - 4)) == 0


def step_hecke_weight2(pari, d):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    ps = HECKE_P[d]
    if d in (43, 67):
        full = pari.mfinit([2 * d * d, 2], 4)
        dim = int(pari.mfdim(full))
        print(f"hecke: M_{2}({2 * d * d}), Eisenstein series included, has dimension {dim}", flush=True)
        W, bad, used = pari.matid(dim), pari.matid(dim), []
        for p in ps:
            T = pari.mfheckemat(full, p)
            ap = pari.ellap(E, p)
            W = W * pari.matker((T - ap) * W)
            bad = bad * pari.matker((T - (ap + 2)) * bad)
            used.append(p)
            print(f"  T(p) = a_p(E) at p in {used}: dimension {len(W)}; with a_p + 2: dimension {len(bad)}",
                  flush=True)
        top = sturm(2 * d * d)
        V = pari.mfcoefs(full, top) * W
        an = pari.ellan(E, top)
        cols = [[int(an[n - 1]) if n else 0 for n in range(top + 1)],
                [int(an[n // 2 - 1]) if n % 2 == 0 and n else 0 for n in range(top + 1)]]
        both = pari.matrix(top + 1, 2, [cols[j][n] for n in range(top + 1) for j in range(2)])
        span = int(pari.matrank(pari.concat(V, both)))
        assert len(W) == 2 and len(bad) != 2 and span == 2
        print(f"  f(z) and f(2z) lie in that part, to m = {top}, past the Sturm bound of Γ0({2 * d * d}): rank {span}, "
              f"so it is their span, on which T(p) = a_p(E) at every p ∤ {2 * d}", flush=True)
        print(f"  [weight 2 by mfinit: {time.time() - t0:.0f} s, peak memory {peak_mb()} MB]", flush=True)
    t1 = time.time()
    try:
        n, (good, wrong) = weight2_symbols(pari, d, ps)
    except cypari2.PariError as err:
        print(f"  plus modular symbols of Γ0({2 * d * d}): not done, msinit({2 * d * d}, 2, 1) failed after "
              f"{time.time() - t1:.0f} s, peak memory {peak_mb()} MB: {str(err).splitlines()[0]}", flush=True)
        done("hecke, weight 2", t0)
        return
    print(f"  plus modular symbols of Γ0({2 * d * d}), dimension {n}: common eigenspace T(p) = a_p(E) at p in "
          f"{list(ps)}: dimension at most {good}; with a_p + 2: at most {wrong}", flush=True)
    assert good == 2 and wrong != 2
    ne, inv, ctl = eisenstein_part(pari, d)
    assert int(pari.ellap(E, 3)) == 0 and inv and ctl and ne == len(cusps_of(2 * d * d)) - 1
    print(f"  E_2(Γ0({2 * d * d})) has dimension {ne}, the number of cusps less 1, and T(3) is invertible on it, as "
          f"a₃ = 0; control, T(3) − 4 is singular: {ctl}. So M_2 = S_2 ⊕ E_2 has the same eigenspace as S_2",
          flush=True)
    print(f"  [weight 2 by modular symbols: {time.time() - t1:.0f} s, peak memory {peak_mb()} MB]", flush=True)
    print(f"  S_3/2({4 * d * d}) is not computed (step mftime). By inert_190_level.py, G± lie in "
          f"S_3/2(Γ0({4 * d * d})); with T(9) = a₃ and T(25) = a₅ on G± (step counts) and the eigenspace above, "
          f"the eigenform argument of proofs/inert-190.md puts G± in Waldspurger's space", flush=True)
    done("hecke, weight 2", t0)


def step_symbols(pari, ds=(11, 19)):
    """the Hecke action on the cuspidal plus modular symbols of Γ0(2d²) is that of S_2(Γ0(2d²)): equal dimensions and
    characteristic polynomials of T(3), T(5) against mfinit, with the characteristic polynomial of T(5) as the control
    for T(3)"""
    t0 = time.time()
    for d in ds:
        N = 2 * d * d
        M = pari.msinit(N, 2, 1)
        S = pari.mscuspidal(M)
        mf = pari.mfinit([N, 2], 1)
        assert int(pari.msdim(S)) == int(pari.mfdim(mf))
        cps = {p: (pari.charpoly(pari.mshecke(M, p, S)), pari.charpoly(pari.mfheckemat(mf, p))) for p in (3, 5)}
        assert all(a == b for a, b in cps.values()) and cps[3][0] != cps[5][1]
        print(f"symbols: d = {d}: cuspidal plus symbols of Γ0({N}) have dimension {int(pari.msdim(S))} = dim "
              f"S_2(Γ0({N})); the characteristic polynomials of T(3) and T(5) equal those on S_2; control, "
              f"T(3) against T(5): differ", flush=True)
    done("symbols", t0)


def step_u4(pari, ds=(11, 19)):
    """U(4) maps S_3/2(Γ0(4d²)) into itself, as the lemma of proofs/inert-190.md says: the coefficients a(4n) of the
    PARI basis lie in its span to m = Sturm bound of Γ0(16d²) + 1; U(2), which only maps into level 8d², does not"""
    t0 = time.time()
    for d in ds:
        mf = pari.mfinit([4 * d * d, pari("3/2")], 1)
        dim, B = int(pari.mfdim(mf)), sturm(16 * d * d) + 1
        C = pari.mfcoefs(mf, 4 * B)
        base = pari.matrix(B + 1, dim, [C[n, j] for n in range(B + 1) for j in range(dim)])
        ranks = []
        for m in (4, 2):
            img = pari.matrix(B + 1, dim, [C[m * n, j] for n in range(B + 1) for j in range(dim)])
            ranks.append(int(pari.matrank(pari.concat(base, img))))
        assert ranks[0] == dim and ranks[1] > dim
        print(f"u4: d = {d}: dim S_3/2(Γ0({4 * d * d})) = {dim}; with the images under U(4) to m = {B}, past the Sturm "
              f"bound of Γ0({16 * d * d}), the rank is {ranks[0]}; control, with the images under U(2): {ranks[1]}",
              flush=True)
    done("u4", t0)


def step_mftime(pari, ds):
    """mfinit([4d², 3/2], 1) at small d, and the time and memory it would take at 4·43²"""
    t00, pts = time.time(), []
    for d in ds:
        t0 = time.time()
        mf = pari.mfinit([4 * d * d, pari("3/2")], 1)
        dim, t1 = int(pari.mfdim(mf)), time.time() - t0
        t0 = time.time()
        pari.mfheckemat(mf, 9)
        pts.append((d, dim, t1, peak_mb()))
        print(f"mftime: mfinit([{4 * d * d}, 3/2], 1): dimension {dim}, {t1:.0f} s, peak memory so far {peak_mb()} MB; "
              f"T(9): {time.time() - t0:.0f} s", flush=True)
    (_, d0, t0_, m0), (_, d1, t1_, m1) = pts[-2], pts[-1]
    e_t, e_m = math.log(t1_ / t0_) / math.log(d1 / d0), math.log(m1 / m0) / math.log(d1 / d0)
    dim43 = d1 * (4 * 43 * 43 * (1 + 1 / 43)) / (4 * ds[-1] ** 2 * (1 + 1 / ds[-1]))
    print(f"  exponents in the dimension from the last two points: time {e_t:.2f}, memory {e_m:.2f}; at 4·43² "
          f"(dimension about {dim43:.0f}): about {t1_ * (dim43 / d1) ** e_t / 3600:.1f} h and "
          f"{m1 * (dim43 / d1) ** e_m / 1024:.0f} GB", flush=True)
    done("mftime", t00)


def step_hecke(pari, d):
    if d >= 43:
        return step_hecke_weight2(pari, d)
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    mf = pari.mfinit([4 * d * d, pari("3/2")], 1)
    full = pari.mfinit([2 * d * d, 2], 4)
    dim = int(pari.mfdim(mf))
    K, W, used = pari.matid(dim), pari.matid(int(pari.mfdim(full))), []
    for p in (p for p in range(3, 200) if pari.isprime(p) and p != d):
        ap = pari.ellap(E, p)
        used.append(p)
        K = K * pari.matker((pari.mfheckemat(mf, p * p) - ap) * K)
        W = W * pari.matker((pari.mfheckemat(full, p) - ap) * W)
        if p >= 13 and len(W) == 2:
            break
    print(f"hecke: S_3/2({4 * d * d}) has dimension {dim}; T(p²) = a_p(E) at p in {used}: dimension {len(K)}; "
          f"M_2({2 * d * d}), Eisenstein series included, where T(p) = a_p(E) at those p: dimension {len(W)}, "
          f"so only f(z) and f(2z)", flush=True)
    top4 = sturm(16 * d * d) + 1
    g = kohnen(pari, d, CURVES[d], 4 * top4)
    V = pari.mfcoefs(mf, 4 * top4) * K
    for cls in (1, -1):
        for name, vec, n in (("g", [int(x) for x in g[cls]], 4 * top4), ("g|U(4)", [int(g[cls][4 * j]) for j in
                                                                                  range(top4 + 1)], top4)):
            Vs = pari.matrix(n + 1, len(K), [V[m, j] for m in range(n + 1) for j in range(len(K))])
            col = pari.matrix(n + 1, 1, vec[:n + 1])
            ok = int(pari.matrank(pari.concat(Vs, col))) == len(K)
            print(f"  {name} of class {cls:+d}, to m = {n}, in that part: {ok}", flush=True)
    done("hecke", t0)


def step_classes(pari, d, top=4000):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    M, xm = pari.msfromell(E, -1)
    om = E.omega()
    tau = om[1] / om[0]
    gap = abs(tau - (d - pari.sqrt(-d)) / (2 * d))

    def symbol(D):
        n = -D
        return sum(int(pari.kronecker(D, a)) * Fraction(str(pari.mseval(M, xm, pari(f"[{a}/{n}, oo]"))))
                   for a in range(1, n) if math.gcd(a, n) == 1)

    scale = set()
    for D in (-3, -4, -7, -8, -15, -20, -23, -24):
        if D % d == 0:
            continue
        Et = pari.ellinit(pari.elltwist(E, D))
        L = pari.ellL1(Et) if int(pari.ellrootno(Et)) == 1 else 0
        sD = symbol(D)
        if sD:
            scale.add(round(float(L * pari.sqrt(-D) / (sD * pari.imag(om[1]))), 12))
    print(f"classes: ω₂/ω₁ − (d − √−d)/(2d) = {float(gap):.1e}; L(E^(D), 1) √|D| / (s(D) Im ω₂) = {scale}", flush=True)
    assert len(scale) == 1 and gap < 1e-30
    k = Fraction(next(iter(scale))).limit_denominator(100)
    if d >= 43:
        g = {cls: fixed_g(d, AUX[d], combos_for(pari, d)[cls], top)[0] for cls in (1, -1)}
    else:
        g = kohnen(pari, d, CURVES[d], top)

    def two_class(m):
        n, kind = (m, "n") if m % 4 == 3 else (m // 4, "4n")
        return (kind, n % 8) if n % 2 else (kind, 2 * ((n // 2) % 8))

    found = {}
    for m in range(3, top + 1):
        if m % d == 0 or not pari.isfundamental(-m):
            continue
        cls = legendre(-m, d)
        key = (two_class(m), cls)
        if key in found or g[cls][m] == 0:
            continue
        lhs = -k * symbol(-m) / 2
        if lhs:
            found[key] = (m, lhs, int(g[cls][m]), lhs / int(g[cls][m]) ** 2)
    good = 0
    for key, (m, lhs, gm, c) in sorted(found.items()):
        good += c == CONST[d][key[1]]
        print(f"  class {key}: m = {m}, √(dm) L/Ω = {lhs}, g(m) = {gm}, constant {c}", flush=True)
    print(f"  {len(found)} classes, the constant c± of (190) at {good}", flush=True)
    assert len(found) == 16 and good == 16
    wrong = {1: CONST[d][1] * 2, -1: CONST[d][-1] * 2}
    assert not any(c == wrong[key[1]] for key, (_, _, _, c) in found.items())
    print("  control, c± doubled: at 0 of the 16", flush=True)
    done("classes", t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=11, choices=(11, 19, 43, 67, 163))
    ap.add_argument("--q", type=int)
    ap.add_argument("--step", choices=("counts", "hecke", "classes", "mftime", "symbols", "u4"))
    ap.add_argument("--mem", type=float, default=4, help="PARI stack in GB; 14 for the weight 2 step at d = 67")
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(int(a.mem * 10 ** 9))
    pari.set_real_precision(60)
    if a.step == "mftime":
        step_mftime(pari, (11, 19, 23))
    if a.step == "symbols":
        step_symbols(pari)
    if a.step == "u4":
        step_u4(pari)
    if a.step in (None, "counts"):
        step_counts(pari, a.d, a.q or AUX[a.d])
    if a.step in (None, "hecke"):
        step_hecke(pari, a.d)
    if a.step in (None, "classes"):
        step_classes(pari, a.d)


if __name__ == "__main__":
    main()
