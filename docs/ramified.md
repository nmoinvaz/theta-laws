# The ramified prime

Notation is on [notation.md](notation.md), $`e`$ and the lattices of index $`n`$ on [pairs.md](pairs.md#every-n), (207) on [pairs.md](pairs.md#the-eisenstein-value), and (211) on [brandt.md](brandt.md). Status and controls are on [status3.md](status3.md).

(207) reads $`e`$ at the six fields of (199) on the supersingular curve mod $`d`$, with $`\mathbb Q(i)`$ and $`K`$ trading places. At $`d = 3`$ the same algebra gives (212): over $`\mathbb Q(\sqrt{-3})`$, $`e(L)`$ is one coordinate of the endomorphism whose kernel is the subgroup of $`L`$.

## The law

Let $`K = \mathbb Q(\sqrt{-3})`$ and $`B = K + Ki`$, with $`i^2 = -1`$ and $`iu = \bar u i`$, the quaternion algebra ramified at 3 and $`\infty`$. Its maximal order $`\mathcal O = \mathcal O_K + \mathcal O_K i`$ is the endomorphism ring of $`y^2 = x^3 - x`$ over $`\bar{\mathbb F}_3`$, with $`i`$ as in (207).

Let $`n`$ be built from primes $`\equiv 1 \bmod 3`$ and $`\lambda = \prod \bar\pi_p^e`$, with $`\bar\pi_p`$ as in (198). Let $`M`$ be the $`n`$-torsion, a simple module over $`\mathcal O/n\mathcal O`$, and $`P`$ a generator of the kernel of $`\lambda`$ on $`M`$. As in (207), each lattice $`L \supset n\mathbb Z^2`$ gives the subgroup $`\ell_L = \{(l + ki)P : (k, l) \in L\}`$. At cyclic $`L`$, an $`\alpha_L \in \mathcal O`$ of norm $`n`$ has kernel $`\ell_L`$, unique up to the units on the left. Write $`\alpha_L = u + vi`$ with $`u, v \in \mathcal O_K`$. Then:

```math
\text{(212)}\quad e(L) \equiv y \pmod 3 \text{ at odd } \psi, \qquad e(L) = \frac{2}{3} - y^2 \text{ at even } \psi, \qquad uv = x + y\sqrt{-3}
```

with $`x`$ and $`y`$ in $`\frac12\mathbb Z`$. At $`L = p^j L'`$, $`\alpha_L = p^j \alpha_{L'}`$, and $`e(L) = e(L')`$ since $`p^2 \equiv 1 \bmod 3`$. The sign is fixed: with $`\lambda`$ for $`\bar\lambda`$, $`y`$ changes sign.

## What it gives

- $`e`$ factors through the class of $`\alpha_L`$ in $`\mathcal O^\times \backslash (\mathcal O/3\mathcal O)^\times`$. At norm $`\equiv 1 \bmod 3`$ there are three classes, with $`y \equiv 0`$, 1 and $`-1`$. These are the three vertices of (211) over $`\mathbb Q(\sqrt{-3})`$. The $`p + 1`$ neighbours of $`L`$ have the endomorphisms $`\beta\alpha_L`$ with $`\beta`$ of norm $`p`$, and $`B(p)`$ counts them by class, as a Brandt matrix counts ideals. So (211) holds there with no sign at any depth.
- At a prime, with (202), it gives $`\beta_\psi = \sum e_g \psi(g)`$ of (201) over $`g \in (\mathbb Z/p)^\times/\pm 1`$, and so $`T`$ of (198) with its sign, from $`\mathcal O/3\mathcal O`$ alone, as (207) does for (199) from $`\mathbb F_{d^2}`$.
- (207) reads $`e`$ through $`E_k(E_L, \omega_L)`$, which depends on $`\alpha_L`$ through $`j(E_L)`$ and $`\alpha_L \bmod \sqrt{-d}`$. At $`d = 3`$ there is one supersingular $`j`$, and $`\alpha_L \bmod \sqrt{-3}`$ lies in $`\mu_4`$, the image of the units, so it carries nothing. (212) reads the next digit, $`\alpha_L \bmod 3`$.
- Over $`\mathbb Q(\sqrt{-2})`$, with $`\mathcal O`$ maximal in $`(-1, -2)`$ and $`\mathfrak P = \sqrt{-2}\,\mathcal O`$, the class of $`\alpha_L \bmod \mathfrak P^4`$ fixes $`\lvert e(L) \rvert`$ on every line, the same function at every prime. The $`\theta`$ line vanishes on four of the eight classes and the $`\vartheta`$ lines on the other four. The class mod $`\mathfrak P^5`$ fixes $`e`$ at each prime, but not with one sign at all of them.
- Over $`\mathbb Q(i)`$, with the Hurwitz order and $`\mathfrak P = (1 + i)\mathcal O`$, the class mod $`\mathfrak P^5`$ fixes $`\lvert e \rvert`$ in the same way. The two parities of $`\psi`$ vanish on complementary halves of the 16 classes. No $`\mathfrak P^r`$ with $`r \le 5`$ fixes $`e`$.
- The sign missing over $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$ is the one (211) needs at each depth over those fields.

## Checks

[ramified.py](../laws/ramified.py) runs [hexorbits.py](../laws/hexorbits.py) at every $`n < 1000`$ built from primes $`\equiv 1 \bmod 3`$, 111 of them:

| | Lattices | Cyclic | $`\bar\lambda`$ for $`\lambda`$ | $`(2k, l)`$ for $`(k, l)`$ |
|---|---|---|---|---|
| odd $`\psi`$, $`e \equiv y`$ | 55,808 of 55,808 | 55,762 | 0 of 37,248 | 0 of 37,032 |
| even $`\psi`$, $`e = \frac23 - y^2`$ | 55,808 of 55,808 | 55,762 | | 0 of 24,684 |

- The controls count the lattices where they predict another value. At even $`\psi`$, $`\bar\lambda`$ predicts the same value everywhere.
- The units leave three classes at the norms 7 to 43, with $`y = 0`$, $`-1`$ and 1.
- Over $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$, at the 20 and 21 split primes below 200, every line and the first $`b`$: the classes of $`\alpha_g`$ mod $`\mathfrak P^3`$ to $`\mathfrak P^6`$, with the results above. Over $`\mathbb Q(i)`$, $`\mathfrak P^6`$ has 64 classes, too many to test $`e`$ at these primes.

## Sources

No source found gives (212). The setting is Deuring's: a CM curve reduces to a supersingular one at a prime that does not split, and its endomorphism ring is then a maximal order of the quaternion algebra ramified there ([arXiv 2005.01537](https://arxiv.org/pdf/2005.01537)). Classes of orders of non-squarefree level and their Brandt matrices are [Pizer's](https://en.wikipedia.org/wiki/Brandt_matrix); [arXiv 2211.13156](https://arxiv.org/pdf/2211.13156) computes such classes. (212) is checked only.
