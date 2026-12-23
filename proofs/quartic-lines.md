# Proofs: the quartic lines of (188) over Q(i)

The statement is on [congruent.md](../docs/congruent.md), and the notation is on [notation.md](../docs/notation.md). The finite checks are [quartic-lines/lines.py](quartic-lines/lines.py), with output in [proofs_quartic-lines.txt](../results/proofs_quartic-lines.txt). The page follows [twist-phases.md](twist-phases.md), which does the same for (185) at $`\tau_n`$, and uses its Lemma G and Theorem B.

| Law | Status | Rests on |
|---|---|---|
| (188): the fourth powers at $`b`$ odd and $`b`$ even, at every $`\varphi`$ | proved | Theorem P′ and Corollary F′ below; Lemma G of [twist-phases.md](twist-phases.md#lemma-g); the Gauss sum mod $`16\lvert f \rvert`$ [BEW, Theorem 1.5.4] |
| (188): $`B`$ is the BSD quotient of $`y^2 = x^3 - Dx`$ at $`b`$ odd and of $`y^2 = x^3 + 2Dx`$ at $`b`$ even | proved | Theorem B′ below; (178) on [gaussian-lines.md](gaussian-lines.md); Ireland–Rosen; the supplement to quartic reciprocity; Tate's algorithm |
| (188): $`B`$ is an integer | proved, citing Burungale–Flach | Theorem B′; at $`D = p^2`$, Theorem B of [twist-phases.md](twist-phases.md#theorem-b-the-curves-and-ш) |
| (193), (195), (197): the fourth power of each factor $`S_\psi(w)`$ | proved | Theorem P′, at every order |
| (193), (195), (197): the products over the orbits, and $`B`$, $`T`$ integers | not proved | see the last section |

## Setting

Let $`n \ne 1`$ be squarefree with every prime $`\equiv 1 \pmod 4`$, $`b`$ an integer of either parity with $`b^2 \equiv -1 \pmod{n^2}`$, $`\pi_p`$ primary with $`\pi_p \mid b - i`$ at each $`p \mid n`$, and $`\pi_n = \prod_p \pi_p = x + yi`$, primary of norm $`n`$. As on [twist-phases.md](twist-phases.md#setting), $`\bar\pi_n^2 \mid b + i`$. Let

```math
w = \frac{b + i}{16n^2}, \qquad m = \frac{b^2 + 1}{n^2}, \qquad S_\varphi(\tau) = \sum_{k \equiv 1\ (4)} \varphi(k)\, e^{2\pi i k^2 \tau},
```

with $`S_1`$ the same sum without a character. $`\varphi`$ is a character mod $`n`$ nontrivial at each $`p \mid n`$, of any order and parity, and $`G(\varphi) = \sum_{x \bmod n} \varphi(x)\, e^{2\pi i x/n}`$. At $`b`$ odd, $`b^2 + 1 \equiv 2 \pmod 8`$, so $`m \equiv 2 \pmod 8`$. At $`b`$ even, $`m`$ is odd.

Write $`\bar\pi_n^2 = g + fi`$, so $`g = x^2 - y^2`$ and $`f = -2xy`$, and let $`e = (g - fb)/n^2`$ and

```math
M = \begin{pmatrix} n^2 e & -(2be + mf)/16 \\ 16 n^2 f & n^2 e \end{pmatrix}.
```

The upper right entry need not be an integer. The proofs below use only $`a/c`$ and $`\det M`$.

## Lemma M′

1. $`e`$ is an integer, $`n^2e^2 + 2bef + mf^2 = 1`$, $`e \equiv 1 \pmod 4`$, $`f \equiv 0 \pmod 4`$, and $`(-1)^{f/4} = (2/n)`$.
2. $`\det M = n^2`$, $`Mw = -\bar w`$, and $`16n^2fw + n^2e = \bar\pi_n^2`$.
3. $`(f/p) = 1`$ at each $`p \mid n`$.

*Proof.* (1) $`g - fb = \bar\pi_n^2 - f(b + i)`$ is a rational integer divisible by $`\bar\pi_n^2`$, so by its conjugate $`\pi_n^2`$ too, and $`n^2 \mid g - fb`$. The norm of $`\bar\pi_n^2 = (n^2e + fb) + fi`$ is $`n^2`$, and $`(n^2e + fb)^2 + f^2 = n^2(n^2e^2 + 2bef + mf^2)`$, as $`f^2(b^2 + 1) = n^2mf^2`$. As $`\pi_n`$ is primary, $`x`$ is odd and $`y`$ is even. So $`4 \mid f`$, $`g \equiv 1 \pmod 4`$, and $`n^2 e = g - fb \equiv 1 \pmod 4`$. Last, $`(-1)^{f/4} = (-1)^{y/2}`$, and $`n = x^2 + y^2 \equiv 1 + y^2 \pmod 8`$ is $`\equiv 1 \pmod 8`$ exactly when $`4 \mid y`$.

(2) $`\det M = n^4e^2 + n^2f(2be + mf) = n^2`$ by (1). A matrix $`(a, \beta; c, a)`$ maps $`w`$ to $`-\bar w`$ when $`2a\, \mathrm{Re}\, w + \beta + c\lvert w \rvert^2 = 0`$. Here that is $`eb/8 - (2be + mf)/16 + mf/16 = 0`$, as $`\lvert w \rvert^2 = m/(256n^2)`$. And $`16n^2fw + n^2e = f(b + i) + n^2e = \bar\pi_n^2`$.

(3) Mod $`\pi_p`$, $`b \equiv i`$ and $`n \equiv 0`$, so $`\bar\pi_n^2 \equiv 2fi`$. $`\bar\pi_n`$ is prime to $`\pi_p`$, so $`(2fi/\pi_p)_2 = 1`$, and $`(i/\pi_p)_2 = (-1)^{(p-1)/4} = (2/p)`$ gives $`(f/p) = 1`$. ∎

Since $`n^2e^2 \equiv 1 \pmod f`$, $`f`$ is prime to $`n`$ and to $`e`$, and $`e`$ is odd. Let $`\varepsilon = \mathrm{sign}\, f`$, and let $`\bar e`$ and $`\bar n`$ be the inverses of $`e`$ and $`n`$ mod $`16\lvert f \rvert`$. Both are $`\equiv 1 \pmod 4`$. Put

```math
X = e - \bar e\, \bar n^2, \qquad H(L) = \sum_{x \bmod 16\lvert f \rvert} e^{2\pi i (ex^2 + Lx)/(16f)}.
```

$`n^2eX \equiv n^2e^2 - 1 = -f(2be + mf) \pmod{16\lvert f \rvert}`$, so $`X \equiv -\bar e\, \bar n^2 f(2be + mf) \pmod{16\lvert f \rvert}`$. $`2be + mf`$ is even: at $`b`$ even both terms are $`\equiv 0 \pmod 4`$, and at $`b`$ odd it is $`\equiv 2 \pmod 4`$, as $`8 \mid mf`$. So $`X/f`$ is an even integer once $`X`$ is taken in its class, and at every odd $`l`$

```math
e^{2\pi i l^2 X/(16f)} = e^{2\pi i X/(16f)}, \qquad \text{as } \frac{(l^2 - 1)X}{16f} = \frac{l^2 - 1}{8} \cdot \frac{X}{2f} \in \mathbb Z.
```

## Lemma A′

At every $`\tau`$ in the upper half plane, with $`s = \tau + e/(16f)`$, $`c`$ the principal root of $`-128i\, n^2f^2 s`$, and $`K(\tau) = c\, H(0)\, e^{2\pi i X/(16f)}/(16\lvert f \rvert n)`$,

```math
S_\varphi(M\tau) = K(\tau)\, G(\varphi)\, \varphi(-8f)\, S_{\bar\varphi}(\tau), \qquad S_1(M\tau) = n\, K(\tau)\, S_1(n^2\tau).
```

*Proof.* By the form, $`M\tau = \frac{e}{16f} - \frac{1}{256n^2f^2 s}`$. Let $`g(t) = e^{-2\pi i t^2/(256n^2f^2s)}`$, so that $`S_\varphi(M\tau) = \sum_k w(k)\, g(k)`$ with $`w(k) = [k \equiv 1 \bmod 4]\, \varphi(k)\, e^{2\pi i k^2 e/(16f)}`$. $`w`$ has period $`N = 16\lvert f \rvert n`$. The Fourier transform of $`g`$ at $`\ell/N`$ is $`c\, e^{2\pi i \ell^2 s/4}`$, and Poisson summation gives

```math
S_\varphi(M\tau) = \frac{c}{N} \sum_{\ell \in \mathbb Z} H_\varphi(\ell)\, e^{2\pi i \ell^2 s/4}, \qquad H_\varphi(\ell) = \sum_{x \bmod N} w(x)\, e^{2\pi i \ell x/N}.
```

**The congruence class.** $`[x \equiv 1 \bmod 4] = \tfrac14 \sum_{j \bmod 4} i^{j(x - 1)}`$ and $`i^{jx} = e^{2\pi i \cdot 4\lvert f \rvert n j x/N}`$, so $`H_\varphi(\ell) = \tfrac14 \sum_j i^{-j} H^0(\ell + 4\lvert f \rvert n j)`$, where $`H^0(L)`$ is the sum without the class.

**The factors.** As in Lemma A of [twist-phases.md](twist-phases.md#lemma-a), write $`x = 16fc_1x_1 + n\bar n x_2`$ with $`16fc_1 \equiv 1 \pmod n`$, $`x_1 \bmod n`$ and $`x_2 \bmod 16\lvert f \rvert`$. Then $`H^0(L) = \bar\varphi(\varepsilon c_1 L)\, G(\varphi)\, H(\varepsilon \bar n L)`$.

**The 2-part.** $`H(L) = 0`$ at odd $`L`$: $`x \mapsto x + 8f`$ multiplies each term by $`e^{\pi i L}`$. At $`L = 2l`$, completing the square with $`e\bar e \equiv 1 \pmod{16\lvert f \rvert}`$ gives $`H(2l) = H(0)\, e^{-2\pi i \bar e l^2/(16f)}`$. So only $`\ell = 2l`$ remain, and with $`l + 2\lvert f \rvert nj`$ in place of $`l`$, the $`j`$-dependent phases are $`e^{-2\pi i \bar e \bar n^2 \varepsilon n j l/4} = i^{-\varepsilon jl}`$ and $`e^{-2\pi i \bar e \bar n^2 f n^2 j^2/4} = 1`$, as $`\bar e\, \bar n \equiv 1 \pmod 4`$ and $`4 \mid f`$. So $`\sum_j i^{-j(1 + \varepsilon l)}`$ is 4 at $`l \equiv -\varepsilon \pmod 4`$ and 0 otherwise, and

```math
S_\varphi(M\tau) = \frac{c}{N}\, G(\varphi)\, H(0) \sum_{l \equiv -\varepsilon\ (4)} \bar\varphi(2\varepsilon c_1 l)\, e^{2\pi i l^2 X/(16f)}\, e^{2\pi i l^2 \tau},
```

using $`e^{2\pi i l^2 s} = e^{2\pi i l^2\tau}\, e^{2\pi i l^2 e/(16f)}`$ and $`e - \bar e\, \bar n^2 = X`$. The $`l`$ are odd, so the phase is $`e^{2\pi i X/(16f)}`$ by the setting. Put $`l = -\varepsilon k`$ with $`k \equiv 1 \pmod 4`$: $`\bar\varphi(2\varepsilon c_1 l) = \bar\varphi(-2c_1)\, \bar\varphi(k)`$, and $`\bar\varphi(-2c_1) = \varphi(-1)\, \bar\varphi(2)\, \varphi(16f) = \varphi(-8f)`$. That is the first identity.

**No character.** The same steps with $`N = 16\lvert f \rvert`$ give the transform $`c\, e^{2\pi i \ell^2 n^2 s/4}`$ and $`H_1(2l) = \tfrac14 H(0)\, e^{-2\pi i \bar e l^2/(16f)} \sum_j i^{-j(1 + \varepsilon l)}`$. The phase is now $`l^2 Y/(16f)`$ with $`Y = n^2e - \bar e \equiv n^2X \pmod{16\lvert f \rvert}`$, and $`(l^2n^2 - 1)X/(16f) \in \mathbb Z`$ at odd $`l`$, so it is again $`e^{2\pi i X/(16f)}`$. So $`S_1(M\tau) = \frac{c}{16\lvert f \rvert} H(0)\, e^{2\pi i X/(16f)}\, S_1(n^2\tau)`$. ∎

## Theorem P′

```math
\overline{S_\varphi(w)} = K(w)\, G(\bar\varphi)\, \bar\varphi(-8f)\, S_\varphi(w), \qquad K(w)^2 = i^{-b}\, (-1)^{mf/4}\, \frac{\bar\pi_n^2}{n^2}, \qquad (-1)^{mf/4} = \begin{cases} 1 & b \text{ odd} \\ (2/n) & b \text{ even} \end{cases}.
```

*Proof.* $`Mw = -\bar w`$ by Lemma M′, so $`S_\psi(Mw) = \overline{S_{\bar\psi}(w)}`$ for every $`\psi`$. Lemma A′ at $`\bar\varphi`$ and $`\tau = w`$ is the first identity.

For $`K(w)^2`$: $`c^2 = -8if(16n^2fw + n^2e) = -8if\, \bar\pi_n^2`$ by Lemma M′. For $`q \equiv 0 \pmod 4`$ and $`a`$ prime to $`q`$, $`\sum_{x \bmod q} e^{2\pi i a x^2/q} = (q/a)(1 + i^a)\sqrt q`$ [BEW, Theorem 1.5.4], whose square is $`2i\, (-4/a)\, q`$. At $`q = 16\lvert f \rvert`$ and $`a = \varepsilon e`$ that gives $`H(0)^2 = 32if`$, as $`(-4/\varepsilon e) = \varepsilon`$. By the setting, $`e^{-2\pi i X/(8f)} = e^{2\pi i \bar e \bar n^2 (2be + mf)/8} = e^{2\pi i (2b + mf)/8} = i^b\, (-1)^{mf/4}`$, as $`\bar e e \equiv 1 \pmod{16}`$, $`\bar n^2 \equiv 1 \pmod 8`$ and $`4 \mid f`$. So $`K(w)^2 = (-8if\bar\pi_n^2)(32if)\, e^{2\pi i X/(8f)}/(256 f^2 n^2)`$, which is the claim. At $`b`$ odd, $`8 \mid mf`$. At $`b`$ even, $`m`$ is odd and $`(-1)^{f/4} = (2/n)`$ by Lemma M′. ∎

## Corollary F′: the fourth powers of (188)

Let $`\varphi = \prod_p (\cdot/\pi_p)_4^{a_p}`$ with $`1 \le a_p \le 3`$, even or odd, and $`\varepsilon_\varphi = (-1)^{\omega(n_1)}(n_2/n_1)`$ as in (185). Then

```math
S_\varphi(w)^4 = i^b\, (-1)^{mf/4}\, \varepsilon_\varphi\, \lvert S_\varphi(w) \rvert^4 \prod_p \frac{\pi_p^{4 - a_p}}{p^{(4 - a_p)/2}}.
```

*Proof.* If $`S_\varphi(w) = 0`$, both sides are 0. Otherwise Theorem P′ reads $`\bar S = \kappa S`$ with $`\kappa = K(w)\, G(\bar\varphi)\, \bar\varphi(-8f)`$, $`\lvert\kappa\rvert = 1`$, and $`S^4 = \lvert S \rvert^4/\kappa^2`$.

- $`\bar\varphi(-8f)^2 = \prod_p (-8f/p)^{a_p} = \prod_p (2/p)^{a_p} = \varphi(-1)`$, by Lemma M′ (3) and $`(-1/\pi_p)_4 = (2/p)`$.
- $`G(\bar\varphi) = \varphi(-1)\, \overline{G(\varphi)}`$. Corollary F of [twist-phases.md](twist-phases.md#corollary-f-the-fourth-powers) computes $`G(\varphi)^2`$ by Lemma G and reciprocity in pairs. Without $`\varphi`$ even, its third step keeps $`\prod_{p \mid n_1} (2/p) = \varphi(-1)`$, so $`G(\varphi)^2 = \varphi(-1)\, \varepsilon_\varphi \prod_{a_p = 1} \sqrt p\, \pi_p \prod_{a_p = 3} \sqrt p\, \bar\pi_p \prod_{a_p = 2} p`$.
- So $`\kappa^2 = e^{2\pi i X/(8f)}\, \varepsilon_\varphi\, \frac{\bar\pi_n^2}{n^2} \prod_{a_p = 1} \sqrt p\, \bar\pi_p \prod_{a_p = 3} \sqrt p\, \pi_p \prod_{a_p = 2} p`$, and $`p^2/\bar\pi_p^2 = \pi_p^2`$ turns $`1/\kappa^2`$ into the claim, as in Corollary F. ∎

With the $`B`$ of (188), $`8\theta_3(i)^4 B^2 = \lvert S \rvert^4/\prod_p p^{(4 - a_p)/2}`$ at $`b`$ odd, and $`\theta_3(i)^4B^2/\sqrt2 = \lvert S \rvert^4/\prod_p p^{(4 - a_p)/2}`$ at $`b`$ even, where $`i^b = (-1)^{b/2}`$. So Corollary F′ is the two fourth powers of (188).

## Theorem B′: the curves and Ш

Let $`D = \prod_p p^{a_p}`$, $`E_D: y^2 = x^3 - Dx`$ and $`E_{-2D}: y^2 = x^3 + 2Dx`$. Let $`k`$ be the number of $`p`$ with $`a_p = 2`$ and $`(Dp^{-2}/p) = 1`$, and $`k'`$ the same with $`(2Dp^{-2}/p)`$. $`Ш`$ is the analytic order, as in Theorem B.

1. $`B = L(E_D, 1)/\Omega(E_D)`$ at $`b`$ odd, and $`B = L(E_{-2D}, 1)/\Omega(E_{-2D})`$ at $`b`$ even, at every $`\varphi`$.
2. At $`b`$ odd, $`B = 2^{\omega + k - 1}\, Ш(E_D)`$ if $`D`$ is not a square, and $`2^{2\omega - 3}\, Ш(E_D)`$ if $`D = n^2`$. At $`b`$ even, $`B = 2^{\omega + k' - 1}\, Ш(E_{-2D})`$.
3. $`B`$ is an integer, given the Birch and Swinnerton-Dyer formula of Burungale and Flach.

*Proof.* **The curves.** The proof of Theorem B on [twist-phases.md](twist-phases.md#theorem-b-the-curves-and-ш) gives $`L(E_D, s) = L(E_0 \otimes \varphi, s)`$ without using that $`\varphi`$ is even. For $`E_{-2D}`$: at primary $`\beta = a + ci`$, $`(-1/\beta)_4 = (-1)^{c/2}`$, and the supplement $`(2/\beta)_4 = i^{-c/2}`$ to quartic reciprocity [Lemmermeyer, Theorem 6.9; IR, Ch. 9, Exercises 32–37] gives $`(-2/\beta)_4 = i^{c/2}`$. So $`\overline{(-2/\beta)_4} = i^{3c/2}`$, as $`c`$ is even, and $`\psi_3(\beta)\, \varphi(\bar\beta/\beta \bmod q) = \overline{(-2D/\beta)_4}\, \beta`$. At a split prime, Ireland–Rosen [IR, Ch. 18 §4, Theorem 5] on $`y^2 = x^3 - (-2D)x`$ give $`a_\ell = \overline{(-2D/\pi)_4}\, \pi + (-2D/\pi)_4\, \bar\pi`$. At $`q \equiv 3 \pmod 4`$, $`a_q = 0`$ and $`\psi_3(-q) = -q`$. $`E_{-2D}`$ has additive reduction at 2 and at each $`p \mid n`$. So $`L(E_{-2D}, s) = L(E_3 \otimes \varphi, s)`$.

**The values and periods.** (178) gives $`L(E_0 \otimes \varphi, 1) = \pi \lvert S_\varphi(w) \rvert^2/(2n)`$ at $`b`$ odd and $`L(E_3 \otimes \varphi, 1) = \pi \lvert S_\varphi(w) \rvert^2/n`$ at $`b`$ even. Theorem B gives $`\Omega(E_D) = 2\varpi/D^{1/4}`$. For $`E_{-2D}`$, $`\Delta = -2^9D^3`$, so the model is minimal. $`(x, y) \mapsto ((2D)^{1/2}x, (2D)^{3/4}y)`$ maps $`E_{-1}(\mathbb R)`$, of period $`\sqrt2\, \varpi`$, onto $`E_{-2D}(\mathbb R)`$ and pulls $`dx/2y`$ back to $`(2D)^{-1/4}\, dx/2y`$. So $`\Omega(E_{-2D}) = 2^{1/4}\varpi/D^{1/4}`$. With $`\theta_3(i)^2 = \sqrt2\, \varpi/\pi`$ and $`D^{1/4} \prod_p p^{(4 - a_p)/4} = n`$, the definitions of $`B`$ in (188) give part 1.

**The local data.** For $`E_D`$ they are in Theorem B: $`c_2 = 2`$, $`\prod_p c_p = 2^{\omega + k}`$, and the torsion has order 4 if $`D`$ is a square and 2 otherwise. For $`E_{-2D}`$ at $`p \mid n`$, Tate's algorithm [Silverman, Advanced Topics, IV.9.4] stops at step 4 with type III where $`a_p = 1`$, at step 9 with type III\* where $`a_p = 3`$, both with $`c_p = 2`$, and at step 6 with type $`I_0^*`$ where $`a_p = 2`$. There the cubic is $`T^3 + 2Dp^{-2}\, T`$, so $`c_p = 3 + (2Dp^{-2}/p)`$, as $`(-1/p) = 1`$. At 2, $`a_4 = 2D`$ and $`a_6 = 0`$, so $`2 \mid a_4`$, $`4 \mid a_6`$ and $`b_8 = -a_4^2 = -4D^2`$ has valuation 2. The algorithm stops at step 4: type III, $`c_2 = 2`$. $`2D`$ is fourth-power free, not 4, and $`-2D`$ is not a square, so $`\lvert E_{-2D}(\mathbb Q)_{\mathrm{tors}} \rvert = 2`$ ([arXiv:1812.10415](https://arxiv.org/abs/1812.10415), Proposition 6.2). Then $`B = Ш \prod_\ell c_\ell/\lvert E(\mathbb Q)_{\mathrm{tors}} \rvert^2`$ is part 2. At $`D = n^2`$ every $`a_p = 2`$ and $`(Dp^{-2}/p) = 1`$, so $`k = \omega`$.

**Integrality.** Where $`L(E, 1) \ne 0`$, Burungale and Flach ([arXiv:2206.09874](https://arxiv.org/abs/2206.09874), Corollary 2) prove that Ш is finite of the analytic order. Where $`L(E, 1) = 0`$, $`B = 0`$. The only exponent of 2 in part 2 that can be negative is $`2\omega - 3`$ at $`D = n^2`$ and $`\omega = 1`$. There $`\varphi = (\cdot/p)`$ is even, and $`B = L(E_D, 1)/\Omega(E_D) = S`$ with the $`S`$ of (185), an integer by Theorem B. ∎

## The checks

[quartic-lines/lines.py](quartic-lines/lines.py) checks each step at every character of the primes below 70 and of four products of two primes, and at the quartic characters of the primes below 400, of the products of two primes below 1,500 and of two products of three primes, at both parities of $`b`$:

| Step | Holds | Control, which fails |
|---|---|---|
| Lemma M′ | 128 of 128 $`(n, b)`$ | $`\pi_n^2`$ for $`\bar\pi_n^2`$: $`e`$ an integer at 0 |
| Lemma A′, at $`\tau = w + (13 + 21i)/(16000n^2)`$ | 1,788 of 1,788; $`S_1`$: 128 of 128 | $`\varphi(8f)`$ for $`\varphi(-8f)`$: 0 of 880 odd |
| $`H(0)^2`$, $`e^{-2\pi i X/(8f)}`$, $`K(w)^2`$ | 128 of 128 | $`-32if`$: 0; $`i^b`$ alone where $`(2/n) = -1`$: 0 of 36 |
| Theorem P′, at every order | 1,229 of 1,229 nonzero | $`\bar\varphi(8f)`$: 0 of 624 odd |
| (188) as stated, both lines | 481 of 481 nonzero, 254 at odd $`\varphi`$ | without $`i^b`$ or $`(-1)^{b/2}(2/n)`$: 0 of 319; $`(-1)^\omega`$ for $`\varepsilon_\varphi`$: 0 of 110 |
| $`(-2/\beta)_4 = i^{c/2}`$ at primary primes of norm below 2,000 | 294 of 294 | $`(2/\beta)_4`$: 136 of 294 |
| $`a_\ell(E_{-2D}) = i^{3c/2}\, \overline{(D/\pi)_4}\, \pi + \mathrm{c.c.}`$ against PARI | 545 of 545 | $`i^{c/2}`$: 261 of 545 |
| $`\Omega(E_{-2D}) = 2^{1/4}\varpi/D^{1/4}`$ | 9 of 9 | $`\sqrt2\, \varpi/D^{1/4}`$: 0 |
| $`B = L(E, 1)/\Omega(E)`$ by PARI, every quartic $`\varphi`$ at 11 $`n`$ | 114 of 114 | the other curve: 14 of 67 nonzero |
| part 2 of Theorem B′, with Ш an integer | 114 of 114, 47 of them 0 | |
| $`E_{-2D}`$ at 2: type III, $`c_2 = 2`$, torsion 2, every $`D \equiv 1 \pmod 4`$ below 400 | all | |
| $`c_p`$ of $`E_{-2D}`$ | 147 of 147 | $`3 + (Dp^{-2}/p)`$ at $`p \equiv 5 \pmod 8`$: 0 of 36 |

## Lean

[QuarticLinesM.lean](../lean/ThetaLaws/Congruences/QuarticLinesM.lean) proves Lemma M′ in integers: $`n^2e^2 + 2bef + mf^2 = 1`$, $`e \equiv 1`$ and $`f \equiv 0 \pmod 4`$, $`(-1)^{f/4} = (2/n)`$, $`\det M = n^2`$, the sign $`(-1)^{mf/4}`$, and $`(f/p) = 1`$ from a Legendre symbol. [QuarticLines.lean](../lean/ThetaLaws/Congruences/QuarticLines.lean) proves $`Mw = -\bar w`$ in a commutative ring, $`n^2 K(w)^2 = i^{-b}(-1)^{mf/4}\,\bar\pi_n^2`$, Theorem P′ and Corollary F′ in any commutative ring, with Lemma A′, the Gauss sum of [BEW], $`G(\varphi)^2`$ of [twist-phases.md](twist-phases.md#corollary-f-the-fourth-powers) and the symmetry $`S_\psi(Mw) = \overline{S_{\bar\psi}(w)}`$ as hypotheses. [QuarticLinesModel.lean](../lean/ThetaLaws/Congruences/QuarticLinesModel.lean) meets them at $`(n, b) = (5, 7)`$ in $`\mathbb F_{641} \times \mathbb F_{641}`$ with $`S \ne 0`$, and its mutants fail. The row is in [lean-ternary.md](../docs/lean-ternary.md). Lean does not check Poisson summation, the orbit products of (193), (195) and (197), or Theorem B′.

## What remains

- **The orbits, (193), (195) and (197).** Theorem P′ holds at every order, so each factor has $`S_\psi(w)^4 = \lvert S_\psi(w) \rvert^4/\kappa_\psi^2`$ with $`\kappa_\psi^2 = K(w)^2\, G(\bar\psi)^2\, \bar\psi(64f^2)`$. The orbit products then need $`\prod_c G(\bar\psi^c)^2`$ exactly. Stickelberger gives its ideal, which is the $`\prod_p \pi_p^{e_p}`$ of (195), but not its root of unity, which carries the sign $`s_\psi`$. That $`B`$ and $`T`$ are integers needs the Birch and Swinnerton-Dyer formula for the CM abelian variety of the orbit, not only for elliptic curves.
- **The remarks under (188).** That at most one of $`\varphi`$ and $`\bar\varphi`$ has $`B \ne 0`$ at odd $`\varphi`$ and $`b`$ odd is not proved here.

[BEW] is B. C. Berndt, R. J. Evans and K. S. Williams, *Gauss and Jacobi Sums*, Wiley 1998; its Theorem 1.5.4 is quoted in this form in [arXiv:2101.08058](https://arxiv.org/abs/2101.08058), and the square is checked above. [IR] is Ireland and Rosen, as on [twist-phases.md](twist-phases.md#lemma-g). Lemmermeyer is F. Lemmermeyer, *Reciprocity Laws: From Euler to Eisenstein*, Springer 2000.
