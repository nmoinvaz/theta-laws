
## At d = 43

$`E = [0, 0, 1, -860, 9707]`$ has conductor 1,849 and CM by $`\mathcal O_K`$, $`K = \mathbb Q(\sqrt{-43})`$, with $`q = 7`$, $`L(E^{(-7)}, 1) = 0.666432`$ and $`(c_+, c_-) = (4, 8)`$. **This does not prove (190) at $`d = 43`$.** Steps 1 and 5 pass, the weight 2 half of Step 3 passes, and the weight 3/2 half of Step 3, the level $`4d^2 = 7{,}396`$ of the counts, is not done. The script runs the three steps with `--d 43 --step counts|hecke|classes`, and the measurement behind "not done" with `--step mftime`. Output, in parts of under 20 minutes each: [inert_190_proof_43.txt](../results/inert_190_proof_43.txt).

**The combinations.** `genus` in [inert_weighted.py](../laws/inert_weighted.py) gives 180 classes of level $`4d^2`$ and discriminant $`16d^3`$ or $`d^3`$ that are rank 1 mod 43, 132 with nonzero counts. With the classes named by their Gram matrices $`A`$, $`\mu`$ and $`v`$ as there, the common kernel of $`T(9) - a_3`$ and $`T(25) - a_5`$ on the counts, supported on one class $`(-m/43) = \pm 1`$, is $`2 g_+ = \sum a_Q S_Q(7m)`$ over 17 forms and $`4 g_- = \sum b_Q S_Q(7m)`$ over 33, with integer $`a_Q`$ and $`b_Q`$ (`COMBOS[43]` in the script):

```
g+: 2 g = sum of coefficient * S over
  +1  [[112, -28, -20], [-28, 136, 48], [-20, 48, 194]]  mu=(26, 15, 23)  v=(1, 0, 0)
  -2  [[106, -42, -26], [-42, 114, 46], [-26, 46, 266]]  mu=(20, 1, 17)  v=(0, 0, 1)
  -1  [[106, -36, -48], [-36, 168, 52], [-48, 52, 184]]  mu=(20, 7, 38)  v=(0, 1, 0)
  +1  [[104, -28, -16], [-28, 120, 44], [-16, 44, 234]]  mu=(18, 15, 27)  v=(1, 0, 3)
  -1  [[98, -38, -4], [-38, 106, -16], [-4, -16, 288]]  mu=(12, 5, 39)  v=(1, 0, 0)
  +2  [[98, -8, -6], [-8, 120, 4], [-6, 4, 218]]  mu=(12, 35, 37)  v=(1, 0, 0)
  -1  [[82, -32, -20], [-32, 88, 12], [-20, 12, 416]]  mu=(39, 11, 23)  v=(1, 0, 2)
  -1  [[80, -36, -20], [-36, 128, 52], [-20, 52, 306]]  mu=(37, 7, 23)  v=(1, 0, 4)
  -1  [[50, -16, -24], [-16, 184, -68], [-24, -68, 328]]  mu=(7, 27, 19)  v=(1, 1, 6)
  +1  [[48, -8, -12], [-8, 202, 88], [-12, 88, 304]]  mu=(5, 35, 31)  v=(1, 0, 4)
  -2  [[42, -18, -20], [-18, 106, -16], [-20, -16, 632]]  mu=(42, 25, 23)  v=(1, 0, 0)
  +1  [[42, -14, -20], [-14, 234, 64], [-20, 64, 288]]  mu=(42, 29, 23)  v=(1, 0, 0)
  +2  [[34, -8, -6], [-8, 184, 52], [-6, 52, 426]]  mu=(34, 35, 37)  v=(1, 0, 1)
  -1  [[26, -2, -10], [-2, 106, 14], [-10, 14, 930]]  mu=(26, 41, 33)  v=(1, 0, 4)
  -2  [[26, -6, -12], [-6, 266, 16], [-12, 16, 376]]  mu=(26, 37, 31)  v=(0, 1, 0)
  +1  [[18, -6, -8], [-6, 346, 60], [-8, 60, 424]]  mu=(18, 37, 35)  v=(1, 1, 3)
  -1  [[8, -4, 0], [-4, 346, -86], [0, -86, 946]]  mu=(8, 39, 0)  v=(1, 1, 1)
g-: 4 g = sum of coefficient * S over
  -2  [[144, -44, -60], [-44, 152, 4], [-60, 4, 154]]  mu=(15, 42, 26)  v=(0, 0, 1)
  +1  [[138, -32, -58], [-32, 152, -4], [-58, -4, 154]]  mu=(9, 11, 28)  v=(0, 0, 1)
  +1  [[138, -58, -8], [-58, 154, -44], [-8, -44, 160]]  mu=(9, 28, 35)  v=(0, 1, 0)
  +2  [[122, -30, -16], [-30, 154, -44], [-16, -44, 160]]  mu=(36, 13, 27)  v=(0, 1, 0)
  +1  [[122, -16, -42], [-16, 160, 76], [-42, 76, 178]]  mu=(36, 27, 1)  v=(1, 1, 5)
  +1  [[96, -32, -36], [-32, 154, -74], [-36, -74, 250]]  mu=(10, 11, 7)  v=(0, 1, 0)
  +1  [[96, -32, -4], [-32, 154, -56], [-4, -56, 208]]  mu=(10, 11, 39)  v=(0, 1, 0)
  +1  [[90, -10, -42], [-10, 154, 62], [-42, 62, 226]]  mu=(4, 33, 1)  v=(0, 1, 0)
  -2  [[90, -10, -12], [-10, 154, -56], [-12, -56, 208]]  mu=(4, 33, 31)  v=(0, 1, 0)
  +1  [[74, -34, -26], [-34, 90, -2], [-26, -2, 474]]  mu=(31, 9, 17)  v=(1, 3, 4)
  +1  [[74, -10, -16], [-10, 178, 44], [-16, 44, 208]]  mu=(31, 33, 27)  v=(1, 1, 2)
  -1  [[74, -2, -16], [-2, 186, -60], [-16, -60, 208]]  mu=(31, 41, 27)  v=(1, 1, 2)
  -2  [[64, -28, -12], [-28, 66, 16], [-12, 16, 744]]  mu=(21, 15, 31)  v=(1, 0, 1)
  -2  [[64, -16, -28], [-16, 90, -36], [-28, -36, 496]]  mu=(21, 27, 15)  v=(1, 0, 1)
  -1  [[64, -24, -12], [-24, 138, 26], [-12, 26, 314]]  mu=(21, 19, 31)  v=(1, 1, 0)
  +2  [[64, -24, -4], [-24, 138, -20], [-4, -20, 312]]  mu=(21, 19, 39)  v=(1, 1, 0)
  -2  [[58, -8, -14], [-8, 96, -4], [-14, -4, 466]]  mu=(15, 35, 29)  v=(1, 3, 1)
  -1  [[58, -26, -18], [-26, 154, 14], [-18, 14, 314]]  mu=(15, 17, 25)  v=(0, 1, 0)
  -1  [[58, -26, -10], [-26, 154, 46], [-10, 46, 322]]  mu=(15, 17, 33)  v=(0, 1, 0)
  +2  [[58, -12, -6], [-12, 216, -64], [-6, -64, 226]]  mu=(15, 31, 37)  v=(1, 0, 2)
  +1  [[56, -12, -16], [-12, 64, 28], [-16, 28, 754]]  mu=(13, 31, 27)  v=(1, 0, 0)
  +1  [[56, -16, -12], [-16, 66, 28], [-12, 28, 752]]  mu=(13, 27, 31)  v=(1, 0, 0)
  -1  [[40, -16, -12], [-16, 58, 22], [-12, 22, 1242]]  mu=(40, 27, 31)  v=(1, 1, 6)
  +1  [[40, -8, -12], [-8, 122, 54], [-12, 54, 554]]  mu=(40, 35, 31)  v=(1, 1, 1)
  -2  [[40, -4, -8], [-4, 138, 18], [-8, 18, 466]]  mu=(40, 39, 35)  v=(1, 0, 1)
  +1  [[24, -4, -4], [-4, 58, -28], [-4, -28, 1864]]  mu=(24, 39, 39)  v=(1, 1, 5)
  -2  [[24, -4, -4], [-4, 144, -28], [-4, -28, 746]]  mu=(24, 39, 39)  v=(1, 0, 4)
  -1  [[24, -8, -4], [-8, 146, 30], [-4, 30, 746]]  mu=(24, 35, 39)  v=(1, 0, 4)
  +1  [[16, -4, -4], [-4, 130, 44], [-4, 44, 1248]]  mu=(16, 39, 39)  v=(1, 1, 4)
  +1  [[16, -4, -8], [-4, 216, -84], [-8, -84, 778]]  mu=(16, 39, 35)  v=(1, 1, 0)
  -1  [[10, -2, -2], [-2, 138, -34], [-2, -34, 1858]]  mu=(10, 41, 41)  v=(1, 0, 2)
  +2  [[10, -4, -4], [-4, 208, 36], [-4, 36, 1240]]  mu=(10, 39, 39)  v=(1, 1, 0)
  +1  [[10, -2, -4], [-2, 482, 104], [-4, 104, 552]]  mu=(10, 41, 39)  v=(1, 1, 5)
```

They equal the $`g_\pm`$ of `inert_weighted.py` at every $`m \le 1{,}000`$, both classes, recomputed from all 180 classes by `--step counts`.

- Step 1: each form has $`N_0 = 362{,}404 = 2^2 \cdot 7^2 \cdot 43^2`$, and the character of the count is trivial at every residue prime to $`N_0`$, by the reciprocity step of Step 1 with $`7 \equiv 43 \equiv 3 \pmod 4`$. The Sturm bound of $`\Gamma_0(N_0)`$ is 79,464.
- Step 2, in place of the comparison with PARI's $`g_\pm`$, which needs the plus space at level 7,396: write $`G_\pm`$ for the combinations. $`T(p^2) G_\pm - a_p G_\pm`$ lies in $`M_{3/2}(\Gamma_0(N_0))`$ for $`p \nmid N_0`$, and its fourth power has weight 6, so it vanishes once its coefficients do past 79,464. The script counts $`G_\pm`$ to $`m = 1{,}986{,}625`$ and finds $`T(9) G_\pm = a_3 G_\pm`$ to $`m = 220{,}736`$ and $`T(25) G_\pm = a_5 G_\pm`$ to $`m = 79{,}465`$, with $`a_3 = a_5 = 0`$. So $`G_\pm`$ are exact eigenforms of $`T(9)`$ and $`T(25)`$ in level $`N_0`$. Controls: one coefficient raised by 1 in a combination, and the eigenvalue $`a_p + 2`$, fail at both primes.
- Step 3, weight 2: PARI's `mfinit([3698, 2], 4)` has dimension 517, and the part where $`T(3) = a_3(E)`$ and $`T(5) = a_5(E)`$ has dimension 2, holding $`f(z)`$ and $`f(2z)`$ to the Sturm bound. With $`a_p + 2`$ the dimension is not 2. The plus modular symbols of $`\Gamma_0(3698)`$ (`msinit`, dimension 475) give the same upper bound 2, in 6 s against 8 min, and are what runs at 67.
- Step 3, weight 3/2: not done. `mfinit([4 * 43**2, 3/2], 1)` has dimension about 380. Measured on `mfinit([4 d^2, 3/2], 1)`: 2 s and 104 MB at $`d = 11`$, 59 s and 840 MB at 19, 201 s and 2.2 GB at 23. The last two points give exponents 2.9 in time and 2.2 in memory in the dimension, so about 2.0 h and 33 GB at 43, on a machine with about 6 GB free. The call was not tried.
- Step 4 and the rest need $`G_\pm \in S_{3/2}(\Gamma_0(7396))`$. Given that, any common eigenform $`h`$ of the $`T(p^2)`$, $`p \nmid 86`$, in the part of $`S_{3/2}(\Gamma_0(7396))`$ where $`T(9) = a_3`$ and $`T(25) = a_5`$ has $`T(p^2) = \lambda_p`$ with $`\lambda_3 = a_3`$ and $`\lambda_5 = a_5`$. Its Shimura lift is in $`M_2(\Gamma_0(3698))`$ with $`T(p) = \lambda_p`$, so in the span of $`f(z)`$ and $`f(2z)`$, and $`\lambda_p = a_p(E)`$ at every $`p`$. So $`G_\pm`$ lie in Waldspurger's $`S_{3/2}(7396, f)`$, and Step 4 applies. Mao, Rodriguez Villegas and Tornaría (arXiv math/0606762, §3.3) state level $`4p^2`$ for such series, without proof. Evidence only: $`G_\pm(49n) + (-n/7)\, G_\pm(n) + 7\, G_\pm(n/49) = a_7 G_\pm(n)`$ at every $`n \le 3{,}000`$, which a form of level 7,396 satisfies and which is not an operator on level $`N_0`$.
- Step 5, the constants. $`\omega_2/\omega_1 = (43 - \sqrt{-43})/86`$ exactly, and $`\kappa`$ is $`c_\pm`$ on all 16 classes, with $`g`$ taken from the combinations. The table assumes Step 4:

| class | $`m_0`$ | $`-s(-m_0)`$ | $`g(m_0)`$ | $`\kappa`$ |
|---|---|---|---|---|
| $`m \equiv 3 \pmod 8`$, + | 3 | 4 | $`1`$ | 4 |
| $`m \equiv 7 \pmod 8`$, + | 7 | 4 | $`-1`$ | 4 |
| $`n \equiv 1 \pmod 8`$, + | 132 | 100 | $`5`$ | 4 |
| $`n \equiv 5 \pmod 8`$, + | 20 | 4 | $`-1`$ | 4 |
| $`n/2 \equiv 1 \pmod 8`$, + | 8 | 4 | $`1`$ | 4 |
| $`n/2 \equiv 3 \pmod 8`$, + | 88 | 36 | $`-3`$ | 4 |
| $`n/2 \equiv 5 \pmod 8`$, + | 104 | 4 | $`1`$ | 4 |
| $`n/2 \equiv 7 \pmod 8`$, + | 120 | 144 | $`6`$ | 4 |
| $`m \equiv 3 \pmod 8`$, − | 35 | 32 | $`-2`$ | 8 |
| $`m \equiv 7 \pmod 8`$, − | 15 | 8 | $`-1`$ | 8 |
| $`n \equiv 1 \pmod 8`$, − | 4 | 8 | $`1`$ | 8 |
| $`n \equiv 5 \pmod 8`$, − | 84 | 72 | $`-3`$ | 8 |
| $`n/2 \equiv 1 \pmod 8`$, − | 520 | 8 | $`1`$ | 8 |
| $`n/2 \equiv 3 \pmod 8`$, − | 152 | 72 | $`3`$ | 8 |
| $`n/2 \equiv 5 \pmod 8`$, − | 40 | 8 | $`1`$ | 8 |
| $`n/2 \equiv 7 \pmod 8`$, − | 56 | 72 | $`-3`$ | 8 |

The control $`c_\pm`$ doubled fails at all 16.

| step at $`d = 43`$ | status | time | peak memory |
|---|---|---|---|
| `counts`, with the reference $`g_\pm`$ to $`m = 1{,}000`$ (201 s of it) | passes | 343 s | 663 MB |
| `hecke`, weight 2, `mfinit` and modular symbols | passes | 490 s (6 s by symbols) | 1,276 MB |
| `hecke`, weight 3/2 | not done | about 2.0 h, extrapolated | about 33 GB, extrapolated |
| `mftime`, `mfinit` at $`d = 11, 19, 23`$ | measurement | 287 s | 2,155 MB |
| `classes` | passes, given Step 4 | 1 s | 86 MB |

## At d = 67 and 163

Both have the same status as $`d = 43`$: the counts and the weight 2 side pass where noted, and the level $`4d^2`$ of the counts is not done. The combinations come from the same kernel, 43 and 85 forms at 67 (`COMBOS[67]`) and 267 and 533 at 163, which `--d 163` recomputes (`inert_sha.genus_combination`). $`c_\pm = (4, 2)`$ at 67 and $`(4, 8)`$ at 163.

| step | $`d = 67`$ | $`d = 163`$ |
|---|---|---|
| `counts`: $`N_0`$, character, Sturm bound, $`T(9)`$, $`T(25)`$ eigen to the bound | passes, $`N_0 = 879{,}844`$, bound 191,352, 1,754 s, 802 MB | not done: $`T(9)`$ needs the counts to $`9 \cdot 1{,}122{,}744`$ over 800 forms, about 1.6 h by the time per form at $`10^6`$ in [inert_sha.txt](../results/inert_sha.txt) |
| `hecke`, weight 2, by plus modular symbols of $`\Gamma_0(2d^2)`$ | passes, dimension 1,141, at most 2, with $`a_p + 2`$ at most 0, 62 s, 1,776 MB | @@163H@@ |
| `hecke`, weight 3/2 | not done, larger than $`d = 43`$ | not done |
| `classes`, 16 constants | passes, 4 s, 241 MB | passes, 985 s, 5,958 MB, including the 2,132-form combination |

Output: [inert_190_proof_67.txt](../results/inert_190_proof_67.txt), [inert_190_proof_163.txt](../results/inert_190_proof_163.txt). The `counts` run at 67 predates the $`T(7^2)`$ evidence line.
