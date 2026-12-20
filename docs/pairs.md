# Pairs in the real cyclotomic field

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status3.md](status3.md).

(197)–(200) give the product of the theta values of $`\psi^h`$ over all $`h \in (\mathbb Z/m)^\times`$ as an integer $`T`$ times $`Q^{\varphi(m)/2}`$. The product splits into the pairs $`\psi^h, \psi^{-h}`$. (201) puts each pair, over $`Q`$, in the real cyclotomic field, with the Galois action on its characters. $`T`$ is then a norm from $`\mathbb Q(\zeta_m)^+`$.

## The law

Let $`\vartheta_\psi`$ and $`Q`$ be those of one of four laws:

- (197) over $`\mathbb Q(i)`$, with $`\vartheta_\psi = S_\psi(w)`$;
- (198) over $`\mathbb Q(\sqrt{-3})`$, with $`\vartheta_\psi = U_\psi`$ and $`Q = c\, \bar\Pi`$;
- (199) over the six fields of (189);
- (200) over $`\mathbb Q(\sqrt{-2})`$.

Let $`m > 2`$ be the order of $`\psi`$, and $`\mathbb Q(\zeta_m)`$ the field of its values. Let $`\varepsilon = 1`$, except over $`\mathbb Q(i)`$ at even $`b`$ when $`\prod_{p \equiv 1 \bmod 8} \psi_p(-1) = -1`$, where $`\varepsilon = i`$. Then:

```math
\text{(201)}\quad \beta_\psi = \frac{\vartheta_\psi\, \vartheta_{\bar\psi}}{\varepsilon\, Q} \in \mathbb Z[\zeta_m + \zeta_m^{-1}], \qquad \beta_{\sigma \circ \psi} = \sigma(\beta_\psi) \quad \text{for every } \sigma \in \mathrm{Gal}(\mathbb Q(\zeta_m)/\mathbb Q)
```

- (197)–(200) are its norms. The product over $`(\mathbb Z/m)^\times`$ is $`\varepsilon^{\varphi(m)/2} N(\beta_\psi)\, Q^{\varphi(m)/2}`$, with $`N`$ the norm from $`\mathbb Q(\zeta_m)^+`$ to $`\mathbb Q`$. So $`T = \varepsilon^{\varphi(m)/2} N(\beta_\psi)`$.
- The sign of $`T`$, open in (197)–(200), is the product of the signs of the $`\varphi(m)/2`$ real conjugates of $`\beta_\psi`$. $`\varepsilon = i`$ forces $`8 \mid m`$, so $`\varepsilon^{\varphi(m)/2} = \pm 1`$.
- Every prime $`q \nmid m`$ divides $`T`$ to a multiple of its residue degree in $`\mathbb Q(\zeta_m)^+`$, the order of $`q`$ in $`(\mathbb Z/m)^\times/\pm 1`$.
- At $`m = 3`$, 4 and 6, $`\beta_\psi`$ is the integer $`T`$.
- At $`8 \mid m`$ over $`\mathbb Q(i)`$, $`\varepsilon`$ is not the parity of $`\psi`$: the primes $`p \equiv 5 \pmod 8`$ do not count.

Over $`\mathbb Q(\sqrt{-2})`$ at $`n = 11`$, $`b = 223`$, $`\lambda = 3 - \sqrt{-2}`$ and $`\psi(2) = e^{2\pi i/5}`$, (201) gives $`\beta_\psi = -2 - 2(\zeta_5 + \zeta_5^{-1}) = -1 - \sqrt5`$, with norm $`T = -4`$. At $`n = 17`$, $`b = 313`$ and $`\psi(3) = e^{2\pi i/8}`$, it gives $`\beta_\psi = -2(\zeta_8 + \zeta_8^{-1}) = -2\sqrt2`$, with $`T = -8`$.

## Checks

[cyclotomic.py](../laws/cyclotomic.py) solves $`\beta_\psi = c_0 + \sum_k c_k (\zeta_m^k + \zeta_m^{-k})`$, $`k < \varphi(m)/2`$, from the $`\varphi(m)/2`$ values $`\beta_{\psi^h}`$. The law holds when every $`c_k`$ is an integer. The scripts of (197)–(200) run it on their ranges, wherever $`\varphi(m)/2 \le 12`$ and $`\lvert \beta \rvert < 10^7`$.

| Law | $`\beta_\psi`$ real | in $`\mathbb Z[\zeta_m]^+`$ | conjugates in an order no $`\sigma`$ gives |
|---|---|---|---|
| (197), [orbits.py](../laws/orbits.py) | 34,737 of 34,737 | 32,904 of 32,904 | 41 of 19,932 |
| (198), [hexorbits.py](../laws/hexorbits.py) | 8,007 of 8,007 | 7,725 of 7,725 | 20 of 4,820 |
| (199), [theta_orbits.py](../laws/theta_orbits.py) | 158,548 of 158,548 | 152,844 of 152,844 | 100 of 95,280 |
| (200), [sqrt2_orbits.py](../laws/sqrt2_orbits.py) | 27,902 of 27,902 | 26,116 of 26,116 | 27 of 17,345 |

With $`\varepsilon`$ from the parity of $`\psi`$ instead, $`\beta_\psi`$ is real at none of the 9,112 where the two differ. At the imaginary $`\beta`$, the action $`\sigma_h(i) = \chi_{-4}(h)\, i`$ on $`\varepsilon`$ puts $`\beta/i`$ in $`\mathbb Z[\zeta_m]^+`$ at none of 4,047, so $`\varepsilon`$ is a constant, not an element of $`\mathbb Q(\zeta_m)`$.

## Sources

(201) is checked only, and no source found gives it. The nearest published results are those of Cohen and Zagier on $`B_\chi = A_\chi A_{\bar\chi}`$, $`A_\chi = \theta_\chi/\eta^{1+2\epsilon}`$ at $`\tau = ip`$, and [Bengoechea](https://arxiv.org/abs/1409.7214), who proves by Shimura reciprocity that the $`B_\chi(ip)`$ of order $`m`$ form one Galois orbit over a ring class field. There $`\theta_\chi(i)\, \theta_{\bar\chi}(i) = \lvert \theta_\chi(i) \rvert^2`$. Here $`\tau`$ is not on the imaginary axis, $`\vartheta_{\bar\psi} \ne \bar\vartheta_\psi`$, and the quotient by $`Q`$ falls to $`\mathbb Q(\zeta_m)^+`$.
