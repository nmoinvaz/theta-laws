# The twists of y² = x³ + 1

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status.md](status.md).

Over $`\mathbb{Q}(\omega)`$, (19) writes $`L(1)`$ of $`y^2 = x^3 + 1`$ and $`y^2 = x^3 - 8`$, twisted by a ring class character of prime conductor, as $`|\theta|^2`$. Its proof matches each theta product to one lattice sum. (20) does the same for $`x^3 + y^3 = 1`$, with Rosu's theta for the characters trivial on the cube roots of unity and an odd theta for the odd ones. It covers the last case of (19). Both proofs match each theta product to one lattice sum, through a single theta series of the line. (181) adds $`y^2 = x^3 - 1`$, at $`\tau/2`$, by the proof of (19). (182) adds $`y^2 = x^3 + 4`$, a cubic twist by 2, with a theta weighted by $`\omega^k`$.

(28) writes $`M_p`$ and $`M'_p`$, the integers of (9) and (10), as differences of ternary counts, signs included. (29) gives $`L(1)`$ of every quadratic twist of $`y^2 = x^3 + 1`$ by such counts, as Tunnell's theorem does for the congruent number curves. (30) carries the theta lines of (28) to squarefree $`n`$, signs included. (31) gives the theta value of $`L(E^{(-2n)}, 1)`$ at $`n \equiv 3 \pmod 4`$, where those of (30) vanish. (32) carries Rodriguez Villegas's twisted square root from $`\mathbb Q(\sqrt{-7})`$ to $`\mathbb Q(\sqrt{-3})`$, where it gives $`L(E^{(-p)}, 1)`$ at inert $`p`$ as well, sign included. (33) and (34) carry it to $`\mathbb Q(i)`$, where it gives Tunnell's $`A - 2B`$ and $`C - 2D`$ at every $`p`$, with one constant and the sign $`i^{-(p-1)/4}`$. (35) gives $`L(E^{(-2p)}, 1)`$ over $`\mathbb Q(\sqrt{-3})`$ from two parts of one theta sum, weighted by $`\sqrt6 - \sqrt2`$. (36) gives $`L(E^{(p)}, 1)`$ from the first part alone, with the sign of (32), so the three prime twists with $`L(1) \ne 0`$ at $`p \equiv 1 \pmod 4`$ each have a twisted square root. (39) gives the counts of (29) for the twists by $`p`$, $`-p`$ and $`-2p`$ mod $`p`$, up to sign, from one central value of weight $`p + 1`$, at split and inert $`p`$. (40) gives $`I(2p) - J(2p)`$ mod $`p`$ at $`p \equiv 3 \pmod 4`$ from the Taylor coefficients of $`\eta^3`$ at $`\sqrt{-3}`$, where (32)–(36) have no quartic character. At inert $`p`$ its sign is the 2-adic level of $`I(2p) - J(2p)`$, and at split $`p`$ a bit of $`h`$. (42) gives the central values of (39) exactly, at every weight, from Taylor coefficients of $`\theta_2, \theta_3, \theta_4`$ and $`\eta^3`$ at $`\sqrt{-3}`$ and $`z_3`$. These are Rodriguez Villegas and Zagier's square roots over $`\mathbb Q(\sqrt{-3})`$. Mod $`p`$, (46) fixes the signs of the first three against the counts of (29), as (40) does for the fourth.

```math
\begin{aligned}
\text{(7)}\quad & Q_n = \prod_{k=1}^{(n-1)/2} \kappa' f(k/\pi_n), \qquad Q_n^2 = (-\sqrt{-3}/\pi_n)_2\, \pi_n \\
& Q_n = \prod_{p \mid n} Q_p \prod_{\{p, q\}} (\bar\pi_p/\pi_q)_2\, (-\sqrt{-3}/\pi_q)_2^{(p-1)/2} \\[6pt]
\text{(8)}\quad & \theta_0(\tau) = q^*\, \theta_4(\sqrt{-3}), \qquad \theta_0(\tau + \tfrac12) = (-2/p)\, q^*\, \theta_3(\sqrt{-3}) \\[6pt]
\text{(9)}\quad & L(E^{(p)}, 1) = \frac{\pi\, |\theta(\tau)|^2}{\sqrt{9 + 6\sqrt3}\; p} \\
& \theta(\tau)^2 = (-12/p)_4 \cdot 12\, c_2\, Ш \cdot \theta_4(\sqrt{-3})\, \theta_0(\tau) \\
& \theta(\tau) = 2\sqrt3\, \theta_4(\sqrt{-3}) \cdot (2/\mathfrak{P})_{12} \cdot M_p\, Q_q, \qquad M_p^2 = c_2\, Ш \\[6pt]
\text{(10)}\quad & L(E^{(-2p)}, 1) = \frac{\pi\, |\theta(\tau + \frac12)|^2}{12^{1/4}\, p} \\
& \theta(\tau + \tfrac12)^2 = (-12/p)_4 \cdot 4\, Ш \cdot \theta_3(\sqrt{-3})\, \theta_0(\tau + \tfrac12) \\
& \theta(\tau + \tfrac12) = 2\, \theta_3(\sqrt{-3}) \cdot (2/q)_3 \cdot M'_p\, Q_q, \qquad (M'_p)^2 = Ш \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(11)}\quad & 6 M_p/\sqrt3 \equiv (-3)^{(p-1)/8}\, w\bigl(\tfrac{p-1}{12}\bigr) \pmod p, \qquad p \equiv 1 \pmod{24} \\
& 2i\, M_p \equiv (-3)^{(p-5)/8}\, w\bigl(\tfrac{p-1}{12}\bigr) \pmod p, \qquad p \equiv 13 \pmod{24}, \quad i \equiv \bigl(\tfrac{p-1}{2}\bigr)! \\[6pt]
\text{(12)}\quad & 2 M'_p \equiv (2/p)\, \bigl(-(2\omega + 1)\bigr)^{(p-1)/4}\, s\bigl(\tfrac{p-1}{4}\bigr) \pmod q \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(26)}\quad & M_p/\sqrt{c_2} \text{ is odd} \iff (2h/p) = -1, \qquad p = h^2 + 3v^2, \quad h \equiv 1 \pmod 3 \\
& M_p/\sqrt{c_2} \equiv \pm 1 \pmod 4 \ \text{ when it is odd, with the sign of } h^{(p-1)/4} \in \{\pm 1, \pm i\} \pmod p \\
& M_p/\sqrt{c_2} \equiv 2 \pmod 4 \iff \bigl((h + v)/p\bigr)_4\, \bigl(2/|h - v|\bigr) = -1, \qquad \text{when } (2h/p) = 1 \\[6pt]
\text{(27)}\quad & M'_p \text{ is odd} \iff (3/p)_4 = -1 \\
& M'_p \equiv \pm 1 \pmod 4 \ \text{ when it is odd, with the sign of } -h^{(p-1)/4}\, \bigl((h + iv)/p\bigr) \in \{\pm i\} \ \text{ at } p \equiv 1 \pmod{24} \\
& \qquad \text{and of } h^{(p-1)/4}\, \bigl((h - v + 2iv)/p\bigr) \in \{\pm i\} \ \text{ at } p \equiv 13 \pmod{24} \\
& M'_p \equiv 2 \pmod 4 \iff (2/p)_4\, \bigl((h + |v|)/p\bigr)_4\, \bigl(2/|h - |v||\bigr) = -1 \ \text{ at } p \equiv 1 \pmod{24} \\
& \qquad \text{and} \iff \bigl((h + |v|)/p\bigr)_4\, \bigl(-1/\tfrac{|v|}{2}\bigr) = -1 \ \text{ at } p \equiv 13 \pmod{24}, \qquad \text{when } (3/p)_4 = 1 \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(28)}\quad & M_p/\sqrt{c_2} = \delta\, \tfrac{J - 2K}{4}, \qquad \delta = (6/p)_4 \ \text{ at } p \equiv 1 \pmod{24}, \quad \delta = i\, (6/p)_4 \ \text{ at } p \equiv 13 \pmod{24} \\
& M'_p = \delta'\, \tfrac{J' - 3K'}{8}, \qquad \delta' = -(2/p)\, \bigl((h + v - 2iv)/p\bigr)\, (-1)^{(h-1)/2} \\
& \theta(\tau) = \tfrac{\sqrt3}{2} \sqrt{c_2}\, \theta_4(\sqrt{-3}) \cdot (2/q)_3\, (3/p)_4\, \iota \cdot (J - 2K)\, Q_q, \qquad \iota = 1 \ \text{ at } p \equiv 1, \quad \iota = i \ \text{ at } p \equiv 13 \pmod{24} \\
& \theta(\tau + \tfrac12) = \tfrac14\, \theta_3(\sqrt{-3}) \cdot (2/q)_3\, \delta' \cdot (J' - 3K')\, Q_q \\[6pt]
\text{(29)}\quad & L(E^{(d)}, 1) = \frac{3\pi\, \theta_4(\sqrt{-3})^2}{2\sqrt{9 + 6\sqrt3}} \cdot \frac{c_2\, \bigl(J(d) - 2K(d)\bigr)^2}{\bigl(3 - (d/3)\bigr) \sqrt d}, \qquad d \gt 0, \quad d \equiv 1 \pmod 4 \\
& L(E^{(d)}, 1) = \frac{\sqrt3\, \pi\, \theta_4(\sqrt{-3})^2}{2\sqrt{9 + 6\sqrt3}} \cdot \frac{\bigl(I(|d|) - J(|d|)\bigr)^2}{\bigl(3 - (|d|/3)\bigr) \sqrt{|d|}}, \qquad d \lt 0, \quad d \not\equiv 1 \pmod 4 \\
& L(E^{(d)}, 1) = 0 \ \text{ at the other } d \text{ prime to } 3, \qquad L(E^{(3d)}, 1) = L(E^{(-d)}, 1) \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(30)}\quad & \theta(\tau) = \tfrac{\sqrt3}{2} \sqrt{c_2}\, \theta_4(\sqrt{-3}) \cdot (2/q)_3\, (-1)^{(h-1)/2}\, \iota \cdot \bigl(J(n) - 2K(n)\bigr)\, Q_q \\
& \theta(\tau + \tfrac12) = -\tfrac14\, \theta_3(\sqrt{-3}) \cdot (2/q)_3 \prod_{p \mid n} \nu_p \cdot \bigl(J'(n) - 3K'(n)\bigr)\, Q_q \\
& \nu_p = (2/p)\, \bigl((h_p + v_p - 2i_p v_p)/p\bigr)\, (-1)^{(h_p-1)/2} \ \text{ at } p \equiv 1 \pmod{12} \\
& \nu_p = i\, (-1)^{(h_p^2 + 2h_p)/8 + (v_p^2-1)/8 + (h_p+2)(v_p-1)/4} \ \text{ at } p \equiv 7 \pmod{12} \\[6pt]
\text{(31)}\quad & \sum_{k \in \mathbb Z} (-4/k)(k/n)\, e^{\pi i k^2 \tau/2} \\
& \qquad = \tfrac14\, \theta_3(\sqrt{-3}) \cdot (2/q)_3\, i^{(b+1)/2} (-1)^{(v-1)/2} \prod_{p \mid n} \nu_p \cdot \bigl(I(2n) - J(2n)\bigr)\, Q_q, \qquad n \equiv 3 \pmod 4 \\
& J'(m) - 3K'(m) = J(2m) - I(2m), \qquad m \equiv 1 \pmod 3 \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(32)}\quad & B_3(1, p) = \frac{\sum_n \chi(n^2+3)\, \theta_{1/2}\bigl(\tfrac{n + \sqrt{-3}}{2p}\bigr) + \sqrt p\, \theta_{1/2}(p z_3)}{S(\chi)\, G(\chi)\, \theta_{1/2}(z_3)} = \pm \frac{I(p) - J(p)}{4}, \qquad p \equiv 1 \pmod 4 \\
& n \equiv 1 \ (\mathrm{mod}\ 16), \qquad \pm = (\mu^*/3)\, (-1)^{\lfloor \mu_1 \mu_2/4 \rfloor}\, \rho, \qquad \chi(3) = i^k, \quad \chi = (\cdot/\mu)_4 \\
& \rho = 1 \ \text{ at } p \equiv 1 \pmod 8, \quad \rho = (-1)^{\lfloor k/2 \rfloor} \ \text{ at } p \equiv 5 \pmod 8 \\[6pt]
\text{(35)}\quad & \zeta_8^{-1} \sum_n \chi(n^2+3)\, \theta_{1/2}\bigl(\tfrac{n + \sqrt{-3}}{p}\bigr) - (\sqrt6 - \sqrt2) \sum_n \chi(n^2+3)\, \theta_{1/2}\bigl(\tfrac{4(n + \sqrt{-3})}{p}\bigr) + \sqrt p\, c(p) \\
& \qquad = \frac{\varepsilon\, (\sqrt6 - \sqrt2)\, \theta_3(\sqrt{-3})\, G(\chi)}{8\, S(\chi)} \bigl(I(2p) - J(2p)\bigr), \qquad p \equiv 1 \pmod 4, \quad n \equiv 1 \ (\mathrm{mod}\ 8) \\
& \varepsilon = (\mu^*/3)\, (2/\mu_1)\, (2/p)\, \rho\, \chi(3), \qquad c(p) = \theta_{1/2}(p\sqrt{-3}) - (\sqrt6 - \sqrt2)\, \theta_{1/2}(4p\sqrt{-3}) \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(36)}\quad & \sum_n \chi(n^2+3)\, \theta_{1/2}\bigl(\tfrac{n + \sqrt{-3}}{p}\bigr) + \zeta_8 \sqrt p\, \theta_{1/2}(p\sqrt{-3}) \\
& \qquad = \pm\, \chi(2)\, \zeta_8^{(2/p)} \cdot \tfrac{\sqrt3}{8}\, \theta_2(\sqrt{-3})\, \sqrt{c_2}\, S(\chi)\, G(\chi) \bigl(J(p) - 2K(p)\bigr), \qquad p \equiv 1 \pmod 4, \quad n \equiv 1 \ (\mathrm{mod}\ 8) \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(39)}\quad & X_1(p) \equiv 3^{-t}\, \frac{c_2\, \bigl(J(p) - 2K(p)\bigr)^2}{4\, (3 - (p/3))}, \quad X_{-4}(p) \equiv 3^{-t}\, \frac{\bigl(I(p) - J(p)\bigr)^2}{4\, (3 - (p/3))}, \\
& X_{-8}(p) \equiv 3^{-t}\, \frac{\bigl(I(2p) - J(2p)\bigr)^2}{4\, (3 - (2p/3))} \pmod p, \qquad p \equiv 1 \pmod 4, \quad t = \tfrac{p-1}{4} \\
& X_8(p) \equiv 3^{(p-3)/4}\, \frac{\bigl(I(2p) - J(2p)\bigr)^2}{4\, (3 - (2p/3))} \pmod p, \qquad p \equiv 3 \pmod 4 \\
& X_\chi(p) = \frac{(k-1)!\, (\pi/\sqrt3)^{k-1}\, s_\chi^{2k-1}}{\Omega^{2k-1}}\, L(\psi^{2k-1} \otimes \chi, k), \qquad k = \tfrac{p+1}{2} \\[6pt]
\text{(40)}\quad & \bigl(I(2p) - J(2p)\bigr)^2 \equiv 6\, \bigl(3 - (2p/3)\bigr) \bigl(\tfrac34\bigr)^m u(m)^2 \pmod p, \qquad p \equiv 3 \pmod 4, \quad m = \tfrac{p-3}{4} \\
& I(2p) - J(2p) \equiv \varepsilon\, 2^{1-m}\, 3^{\lfloor (m+1)/2 \rfloor} \sqrt a\; u(m) \pmod p, \qquad \sqrt a \equiv a^{(p+1)/4} \\
& \varepsilon = \pm 1 \text{ as } I(2p) - J(2p) \equiv 8 \text{ or } 0 \pmod{16} \text{ at } p \equiv 11, \qquad \varepsilon = (-1)^{h(h-2)/8} \text{ at } p \equiv 7 \pmod{12} \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(42)}\quad & X_1(2m+1) = \varepsilon_m\, \frac{g(m)\, \bar g(m)}{6 \cdot 36^m}, \qquad X_{-4}(2m+1) = \frac{v(m)^2}{2 \cdot 4^m}, \\
& X_{-8}(2m+1) = \frac{s(m)^2}{4^m}, \qquad X_8(2m+2) = \frac{u(m)^2}{6 \cdot 36^m} \\
& \varepsilon_m = 1 \text{ at } m \equiv 0, \quad \varepsilon_m = -1 \text{ at } m \equiv 1, \quad g(m) = 0 \text{ at } m \equiv 2 \pmod 3 \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(46)}\quad & I(p) - J(p) \equiv (2/p)\, \Delta(\mu)\, \Lambda_1(r)\, v(m), \qquad I(2p) - J(2p) \equiv (p/3)\, \Delta(\mu)\, \Lambda_2(r)\, s(m) \pmod p \\
& p \equiv 1 \pmod 4, \quad m = \tfrac{p-1}{4}, \qquad \Delta(\mu) = (\mu^*/3) \text{ if } 3 \nmid \mu_1, \quad -(\mu^*/3) \text{ if } 3 \mid \mu_1 \\
& \Lambda_1(r) = 2,\ 2r,\ 2(1+r),\ 2(1-r) \ \text{ as } (2/p)\, 3^m \equiv 1, -1, r, -r, \qquad \Lambda_2 = \tfrac12 \bigl(3 + (p/3)\bigr) \Lambda_1 \\
& J(p) - 2K(p) \equiv (-1)^{\lfloor p/8 \rfloor}\, \Delta_3(\mu)\, \Lambda_3\, g_0(m) \pmod p \\
& g_0(m) = g(m) \text{ at } m \equiv 0, \quad g_0(m) = \frac{g(m)}{1 + \sqrt3} \text{ at } m \equiv 1 \pmod 3 \\
& \Lambda_3 = \frac{4 \cdot 3^{\lfloor (m-1)/2 \rfloor}}{6^m}, \quad \Delta_3 = 1 \ \text{ at } p \equiv 5 \pmod{12} \\
& \Lambda_3 = \frac{2}{3 \cdot 6^m} \text{ or } \frac{2r}{3 \cdot 6^m}, \quad \Delta_3 = (\mu^*/3)\, (-1)^{[8 \nmid v]} \ \text{ at } p \equiv 1 \pmod{24} \\
& \Lambda_3 = \frac{2rv}{h \cdot 6^m} \text{ or } \frac{2v}{h \cdot 6^m}, \quad \Delta_3 = \bigl(-1/\tfrac v2\bigr)\, \Delta(\mu) \ \text{ at } p \equiv 13 \pmod{24}, \qquad \text{as } 3^m \equiv 1 \text{ or } -1 \\
& \hspace{46em}
\end{aligned}
```

```math
\begin{aligned}
\text{(19)}\quad & L(E \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau)|^2}{c_\varphi\, p}, \qquad c_\varphi = \sqrt{9 + 6\sqrt3} \ \text{ if } \varphi(w) = 1, \qquad c_\varphi = \sqrt{6\sqrt3 - 9} \ \text{ if } \varphi(w) = \omega \\
& \theta_r(\tau) + \omega^2\, \theta_{wr}(\tau) + \omega\, \theta_{w^2 r}(\tau) = 0, \qquad L(E \otimes \varphi, 1) = 0 \ \text{ if } \varphi(w) = \omega^2 \text{ and } \varphi(-1) = 1 \\
& L(E^{(-2)} \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau + \frac12)|^2}{12^{1/4}\, p} \\
& L(E^{(2)} \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi(\tau/4)|^2}{12^{1/4}\, p}, \qquad \vartheta_\varphi(z) = \sum_k (-4/k)\, \varphi(k)\, e^{2\pi i k^2 z} \\
& \hspace{46em}
\end{aligned}
```

```math
\text{(181)}\quad L(E^{(-1)} \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau/2)|^2}{48^{1/4}\, n}
```

```math
\begin{aligned}
\text{(182)}\quad & L(E^{(4)} \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi(\tau')|^2}{c'_\varphi\, n}, \qquad c'_\varphi = \tfrac12 \sqrt{27 + 18\sqrt3} \ \text{ if } \varphi(w) = 1, \qquad c'_\varphi = \tfrac12 \sqrt{18\sqrt3 - 27} \ \text{ if } \varphi(w) = \omega^2 \\
& \vartheta_\varphi(\tau') = L(E^{(4)} \otimes \varphi, 1) = 0 \ \text{ if } \varphi(w) = \omega, \qquad L(E^{(16)} \otimes \varphi, 1) = 0 \ \text{ if } \varphi(w) \ne 1 \\
& \vartheta_r(\tau') + \omega\, \vartheta_{wr}(\tau') + \omega^2\, \vartheta_{w^2 r}(\tau') = 0 \ \text{ at } n = p \\
& \hspace{46em}
\end{aligned}
```

- In (7), $`n`$ is squarefree with primes $`\equiv 1 \pmod 3`$, and $`\pi_n \equiv 1 \pmod 3`$ is a product of one prime over each. At a prime, $`\pi_p = -(a + b\omega)`$ with $`a \equiv 2`$ and $`b \equiv 0 \pmod 3`$. The second line takes each pair of primes of $`n`$ once, in either order.
- $`M_p/\sqrt{c_2}`$ and $`M'_p`$ are integers, the analogs of $`A-2B`$ and $`C-2D`$.
- In (19), $`p \equiv 1 \pmod 3`$ suffices. $`\varphi`$ is any nontrivial character of $`(\mathbb{Z}/p)^\times`$, and $`w \equiv \omega \pmod q`$. $`\theta_r(\tau) = \sum_{k \equiv r\ (p)} e^{2\pi i k^2 \tau}`$ and $`\theta_\varphi = \sum_r \varphi(r)\, \theta_r`$. $`E`$ is $`y^2 = x^3 + 1`$ and $`E^{(-2)}`$ is $`y^2 = x^3 - 8`$. $`L(E \otimes \varphi, s) = \sum_\beta \beta\, \varphi(\bar\beta/\beta \bmod q)\, N\beta^{-s}`$, over $`\beta \equiv 1 \pmod{2\sqrt{-3}}`$ prime to $`p`$. $`E^{(-2)} \otimes \varphi`$ multiplies each term by $`(-2/N\beta)`$, and $`E^{(2)} \otimes \varphi`$, for $`y^2 = x^3 + 8`$, by $`(2/N\beta)`$.
- The first, third and fourth lines of (19) hold with $`n`$ for $`p`$ at squarefree $`n`$ with every prime $`\equiv 1 \pmod 3`$, for $`\varphi`$ nontrivial at each prime of $`n`$, as does $`\theta_\varphi(\tau) = 0`$ at $`\varphi(w) = \omega^2`$. At $`\varphi = (\cdot/n)`$ they give (30) and the first line of (31), squared. By (180) on [families.md](families.md#1-l1-as-one-theta-square), the three lines hold at every odd conductor $`N`$ built from split primes, prime powers included, for $`\Phi`$ primitive mod $`N`$.
- In (181), $`n`$, $`b`$, $`\tau`$ and $`\varphi`$ are as in that composite form of (19), and $`E^{(-1)}`$ is $`y^2 = x^3 - 1`$: $`E^{(-1)} \otimes \varphi`$ multiplies each term of $`L(E \otimes \varphi, s)`$ by $`(-4/N\beta)`$. It holds at both classes of $`b`$ mod $`4n^2`$. At odd $`\varphi`$ both sides vanish, and at $`\varphi = (\cdot/n)`$, $`n \equiv 1 \pmod 4`$, it gives $`L(1)`$ of $`y^2 = x^3 - n^3`$. With (19), it gives a line for each twist of $`E`$ by a character of 2-power conductor: $`y^2 = x^3 \pm 1`$ and $`y^2 = x^3 \pm 8`$. It is proved on [composite-19.md](../proofs/composite-19.md#law-181), and by (180) it holds at every odd conductor $`N`$ built from split primes, for $`\Phi`$ primitive mod $`N`$.
- In (182), $`n`$, $`b`$, $`w`$ and $`\varphi`$ are as in the composite form of (19). $`b_3 \equiv 3 \pmod 6`$ with $`b_3 \equiv b \pmod{n^2}`$, $`\tau' = (b_3 + \sqrt{-3})/(6n^2)`$, $`\vartheta_r(z) = \sum_{k \equiv r\ (n)} \omega^k e^{2\pi i k^2 z}`$ and $`\vartheta_\varphi = \sum_r \varphi(r)\, \vartheta_r`$. For $`\beta \equiv 1 \pmod{2\sqrt{-3}}`$ let $`\beta \equiv \omega^{j(\beta)} \pmod 3`$. $`E^{(4)}`$ is $`y^2 = x^3 + 4`$: $`E^{(4)} \otimes \varphi`$ multiplies each term of $`L(E \otimes \varphi, s)`$ by $`\omega^{j(\beta)}`$, and $`E^{(16)} \otimes \varphi`$, for $`y^2 = x^3 + 16`$, by $`\omega^{2j(\beta)}`$. The constants are $`\sqrt3/2`$ times those of (19), with $`\omega^2`$ for $`\omega`$. At $`\varphi = (\cdot/n)`$, $`\varphi(w) = 1`$, and it gives $`L(1)`$ of $`y^2 = x^3 + 4n^3`$ at $`n \equiv 1 \pmod 4`$ and of $`y^2 = x^3 - 4n^3`$ at $`n \equiv 3 \pmod 4`$. $`y^2 = x^3 + 16`$ is $`x^3 + y^3 = 1`$, and at $`\varphi(w) = 1`$ and $`n = p`$ its line is the first of (20). It is proved on [composite-19.md](../proofs/composite-19.md#law-182), and by (180) it holds at every odd conductor $`N`$ built from split primes, for $`\Phi`$ primitive mod $`N`$.
- The second line makes $`\theta_\varphi(\tau) = 0`$ when $`\varphi(w) = \omega^2`$, and then $`L(E \otimes \varphi, 1)`$ vanishes too for even $`\varphi`$, but not for odd ones. (20) gives those. For odd $`\varphi`$ both sides of the first and third lines vanish, and for even $`\varphi`$ both sides of the fourth. For $`\varphi = (\cdot/p)`$ and $`p \equiv 1 \pmod{12}`$, they are the first lines of (9) and (10).
- In terms of $`T`$, (11) reads $`2\sqrt3\, M_p \equiv (3/i)^{(p-1)/4}\, T_{\theta_4}(\sqrt{-3})`$ at either $`\sqrt3`$. (12) reads $`2 M'_p \equiv (3/2i)^{(p-1)/4}\, T_{\theta_3}(\sqrt{-3})`$ with $`\sqrt3 \equiv -i(2\omega+1) \pmod q`$.
- In (26), $`i \equiv \bigl(\tfrac{p-1}{2}\bigr)!`$ as in (11). As $`(h - v)^2 \equiv -2v(h + v) \pmod p`$ and $`(-2v/p) = 1`$, $`h + v`$ is a square mod $`p`$, so $`\bigl((h + v)/p\bigr)_4 = (h + v)^{(p-1)/4} = \pm 1`$. $`(2/|h - v|)`$ is a Jacobi symbol, and either sign of $`v`$ gives the same product.
- Since $`(M_p/\sqrt{c_2})^2 = Ш`$, the first line says Ш is odd exactly when $`(2h/p) = -1`$. The first and third lines certify $`L(E^{(p)}, 1) \ne 0`$ at 2,597 of the 3,431 primes below 150,000. The second gives the sign of $`M_p`$ whenever $`M_p/\sqrt{c_2}`$ is odd.
- In (27), $`v`$ takes the sign with $`q = (h + v\sqrt{-3})`$. Replacing $`q`$ by $`\bar q`$ multiplies $`M'_p`$ by $`(2/p)`$, and at $`p \equiv 13 \pmod{24}`$ it negates the right side of the second line too. Replacing $`i`$ by $`-i`$ negates that right side alone, so $`i`$ must be the factorial. The third line uses $`|v|`$, and $`|v| \equiv 2 \pmod 4`$ at $`p \equiv 13 \pmod{24}`$.
- As $`-3 \equiv (h/v)^2 \pmod p`$ and $`(v/p) = (2/p)`$, $`(2h/p) = (-3/p)_4`$. So the first lines of (26) and (27) read $`(-3/p)_4 = -1`$ and $`(3/p)_4 = -1`$. At $`p \equiv 1 \pmod{24}`$ the third line of (27) is that of (26) times $`(2/p)_4`$. The first and third lines of (27) do not depend on $`q`$, and they certify $`L(E^{(-2p)}, 1) \ne 0`$ at 2,543 of the 3,431 primes below 150,000.
- In (28), $`i`$ and the sign of $`v`$ are as in (27). $`(6/p)_4`$ is $`\pm 1`$ at $`p \equiv 1 \pmod{24}`$ and $`\pm i`$ at $`p \equiv 13 \pmod{24}`$, so $`\delta = \pm 1`$. Replacing $`q`$ by $`\bar q`$ multiplies $`\delta'`$ by $`(2/p)`$, as it does $`M'_p`$. So $`M_p = 0 \iff J = 2K`$ and $`M'_p = 0 \iff J' = 3K'`$, as $`A = 2B`$ in Tunnell's theorem, and $`\delta`$ and $`\delta'`$ give the signs that (26) and (27) leave open. At $`p \equiv 1 \pmod 3`$, $`p = x^2 + 2y^2 + 9z^2`$ forces $`3 \mid y`$, so $`K'`$ also counts $`p = x^2 + 9y^2 + 18z^2`$.
- With (9) and (10), the first two lines of (28) give the last two. As $`\zeta_{12} \equiv -i\omega`$ at the $`\mathfrak{P}`$ of (9), $`(2/\mathfrak{P})_{12}\, (2/p)_4 = (2/\mathfrak{P})_{12}^4 = (2/q)_3`$. In the last two lines $`i`$ is complex. The twelfth-root symbol of (9) drops out, and (9) takes the shape of (10) and (3).
- In (29), $`d \ne 1`$ is squarefree, $`c_2 = 3`$ if $`d \equiv 1 \pmod 8`$ and 1 otherwise, as in (9), and $`(d/3) = \pm 1`$. The constant $`6\pi\, \theta_4(\sqrt{-3})^2/\sqrt{9 + 6\sqrt3} = \sqrt3\, \Gamma(\tfrac13)^3/(2^{4/3}\pi)`$ is the real period of $`y^2 = x^3 + 1`$. Like Tunnell's theorem, (29) holds at composite $`d`$ as well. At the other $`d`$ prime to 3 the root number is $`-1`$. At $`d = 1`$ the first line fails, as $`L(E, 1)`$ is a sixth of the period. It holds there with $`\tfrac23`$, the coefficient at 1 of the cusp form of [twists-29.md](../proofs/twists-29.md), in place of $`J(1) - 2K(1) = -2`$. At $`d = p`$ the first line is (9) with (28), and at $`d = -2p`$ the second gives $`\bigl(I(2p) - J(2p)\bigr)^2 = (J' - 3K')^2`$.
- Purkait proves the first line of (29) in another form. His Theorem 11 makes $`L(E^{(d)}, 1)\sqrt d`$ the period times the square of a coefficient of a form of weight 3/2 and level 576. His Example 2 writes that form with 33 theta series of 30 ternary forms, weighted by $`1/\sqrt6`$, $`\sqrt2`$ and $`\sqrt3`$. Forms of level 72 give him the second line at odd $`|d|`$, up to a constant for each class mod 24. At even $`|d|`$ he checked it to $`|d| \le 1000`$ and left it unproved. The last line holds as $`E^{(3d)}`$ and $`E^{(-d)}`$ are 3-isogenous. (29) puts each line in one difference of two diagonal counts, with one constant.
- In (30), $`n \equiv 1 \pmod 4`$ is squarefree and every $`p \mid n`$ is $`\equiv 1 \pmod 3`$. $`b`$, $`\tau`$, $`\theta`$ and $`Q_q`$ are as in (9) with $`n`$ for $`p`$: $`b`$ is odd with $`b^2 \equiv -3 \pmod{4n^2}`$, $`\tau = (b + \sqrt{-3})/(2n^2)`$, $`q = \prod_{p \mid n} q_p`$ with $`q_p`$ the prime over $`p`$ with $`q_p^2 \mid (b - \sqrt{-3})/2`$, and $`Q_q = \prod_{k=1}^{(n-1)/2} \kappa' f(k/q)`$. As ideals $`q = (h + v\sqrt{-3})`$ and $`q_p = (h_p + v_p\sqrt{-3})`$, with $`h, h_p \equiv 1 \pmod 3`$. $`c_2 = 3`$ if $`n \equiv 1 \pmod 8`$ and 1 otherwise, $`\iota = 1`$ at $`n \equiv 1`$ and $`\iota = i`$ at $`n \equiv 13 \pmod{24}`$, $`(2/q)_3 = \prod (2/q_p)_3`$, and $`i_p \equiv \bigl(\tfrac{p-1}{2}\bigr)! \pmod p`$. Otherwise $`i`$ is complex.
- At $`n = p`$, (30) is the last two lines of (28), as $`(-1)^{(h-1)/2} = (h/p) = (3/p)_4`$ and $`\nu_p = -\delta'`$. At composite $`n`$, $`(-1)^{(h-1)/2} = (h/n)`$ is the Jacobi symbol. At $`p \equiv 7 \pmod{12}`$ there is no $`i_p`$, and $`\nu_p/i`$ depends only on $`h_p`$ and $`v_p`$ mod 8. As $`n \equiv 1 \pmod 4`$, there is an even number of these $`p`$, so $`\prod \nu_p`$ is real. Replacing $`q_p`$ by $`\bar q_p`$ multiplies $`\nu_p`$ by $`(2/p)`$ at either kind of $`p`$. With (29), the first line gives $`L(E^{(n)}, 1)`$ through $`\theta(\tau)`$, as (9) does at primes. Guo, Ye and Yin prove the square of the corresponding theta value for the congruent number curves at composite $`n`$; the signs here have no counterpart there.
- The $`\nu_p`$ of (30) are power residue symbols in $`\mathbb Q(\zeta_{12})`$. Put $`\xi_p = h_p + v_p - 2iv_p`$ and let $`\mathfrak P`$ be a prime of $`\mathbb Q(\zeta_{12})`$ over $`q_p`$. At $`p \equiv 1 \pmod{12}`$, $`\mathfrak P`$ has degree 1, $`i \equiv i_p`$ mod $`\mathfrak P`$, and $`\nu_p = i^{(p-1)/6}\, (\sqrt3\, \xi_p/\mathfrak P)_2`$; this is (30) read through $`(-1)^{(h_p-1)/2} = (3/p)_4`$. At $`p \equiv 7 \pmod{12}`$, $`\mathfrak P = q_p`$ has degree 2 and $`\nu_p = (-1)^{(v_p+1)/2}\, (\xi_p/\mathfrak P)_4`$. There the quadratic symbol of $`\xi_p`$ is the same at every $`q_p`$, so the quartic one carries the sign. By (30) it depends only on $`h_p`$ and $`v_p`$ mod 8.
- In (31), $`n \equiv 3 \pmod 4`$ is squarefree, every $`p \mid n`$ is $`\equiv 1 \pmod 3`$, and $`b`$, $`\tau`$, $`q`$, $`h`$, $`v`$, $`\nu_p`$ and $`Q_q`$ are as in (30). $`(-4/k) = 0`$ at even $`k`$. Here $`(k/n)`$ is odd, so $`\theta(\tau)`$ and $`\theta(\tau + \tfrac12)`$ vanish, and the factor $`(-4/k)`$ makes the character even. The left side moves by $`i`$ when $`b`$ moves by $`2n^2`$, as $`i^{(b+1)/2}`$ does, so the line holds at every odd $`b`$ with $`b^2 \equiv -3 \pmod{4n^2}`$. The number of $`p \equiv 7 \pmod{12}`$ is odd, so $`\prod \nu_p = \pm i`$. $`(-1)^{(v-1)/2}`$ is read from $`v`$ of $`q`$: the product of those of the $`v_p`$ fails at composite $`n`$.
- By (29), $`I(2n) - J(2n)`$ gives $`L(E^{(-2n)}, 1)`$. At $`n \equiv 3 \pmod 4`$ it is the one twist by $`\pm n`$ or $`\pm 2n`$ whose $`L(1)`$ does not vanish throughout. The second line of (31) holds at every $`m \equiv 1 \pmod 3`$, squarefree or not, and both sides vanish at even $`m`$. With it, the second line of (30) reads $`\theta(\tau + \tfrac12) = \tfrac14\, \theta_3(\sqrt{-3})\, (2/q)_3 \prod \nu_p \cdot \bigl(I(2n) - J(2n)\bigr)\, Q_q`$, and the first line of (31) is this right side times $`i^{(b+1)/2} (-1)^{(v-1)/2}`$. Guo, Ye and Yin (Remark 6.4) also move to a sum over odd $`k`$ at $`\tau/4`$ in their even case, for the modulus only. No source found states the second line.
- In (32), $`p \equiv 1 \pmod 4`$ is prime, $`\chi`$ is a quartic character mod $`p`$, $`n`$ runs over $`n \equiv 1 \pmod{16}`$ mod $`16p`$, and $`z_3 = (1 + \sqrt{-3})/2`$. $`\theta_{1/2}`$, $`G(\chi)`$ and $`S(\chi)`$ are as in (17), with $`\chi(3)`$ in place of $`\chi(7)`$. So (32) is RVZ's $`B(1, p)`$ with $`\sqrt{-3}`$ for $`\sqrt{-7}`$, and by (29) $`B_3(1, p)^2`$ gives $`L(E^{(-p)}, 1)`$. The points $`(n + \sqrt{-3})/(2p)`$ exist at every $`p`$. So (32) holds at $`p \equiv 5 \pmod{12}`$, where $`p`$ is inert in $`\mathbb Q(\sqrt{-3})`$ and (9) has no CM point, as well as at $`p \equiv 1 \pmod{12}`$. At $`p \equiv 5`$ the value is the same at both $`\chi`$; at $`p \equiv 1`$ the value at $`\bar\chi`$ is $`\chi(3) = \pm 1`$ times the value at $`\chi`$. The term $`\sqrt p\, \theta_{1/2}(p z_3)`$ is below $`10^{-8}`$ of the sum from $`p = 29`$ on. In the sign, $`\mu = \mu_1 + \mu_2 i`$ is a primary Gaussian prime of norm $`p`$ ($`\mu_1`$ odd, $`\mu_2`$ even, $`\mu_1 + \mu_2 \equiv 1 \pmod 4`$), and $`\mu^*`$ is $`\mu_1`$ if $`3 \nmid \mu_1`$ and $`\mu_2`$ otherwise. At $`p \equiv 1 \pmod{12}`$ the sign is $`-\bigl((\mu_1 - \mu_2)/3\bigr) (-1)^{[12 \mid \mu_2]} (-1)^{\lfloor \mu_1 \mu_2/4 \rfloor}`$, by quartic reciprocity for $`\chi(3)`$, with $`[12 \mid \mu_2]`$ 1 if 12 divides $`\mu_2`$ and 0 otherwise.
- RVZ did not succeed in matching their $`B(1, p)`$ with the coefficients of a form of weight 3/2. Over $`\mathbb Q(\sqrt{-3})`$ the counts of (29) are such coefficients, up to sign. Over $`\mathbb Q(\sqrt{-7})`$, (51) does the same with Dombrowsky's counts. The sign at $`p \equiv 5 \pmod{12}`$ came from a linear form mod 8, solved whole, in 133 columns at the 816 primes below 30,000: octic symbols mod $`(\mu)`$ in $`\mathbb Z[\zeta_{12}]`$, whose residue field is $`\mathbb F_p[\sqrt{-3}]`$, and $`\pm 1`$ bits. Per class mod 24 it reduces to two or three columns, and no permutation of the signs has a form. The rule then held at all 355 primes $`p \equiv 5 \pmod{12}`$ from 30,000 to 45,000, which the search never saw. RV's sequel (Duke 72, 1993) takes discriminants below $`-3`$, and no source found gives (32).
- In (35), $`p \equiv 1 \pmod 4`$ is prime, $`n`$ runs over $`n \equiv 1 \pmod 8`$ mod $`8p`$, $`\zeta_8 = e^{\pi i/4}`$, and $`\chi`$, $`\mu`$, $`\mu^*`$, $`\rho`$ and $`S(\chi)`$ are as in (32). $`(2/\mu_1)`$ is the Jacobi symbol. By (29), $`I(2p) - J(2p)`$ gives $`L(E^{(-2p)}, 1)`$. The two sums are half the parts of $`\sum_n \chi(n^2+3)\, \theta_3\bigl(\tfrac{n + \sqrt{-3}}{4p}\bigr)`$ whose index $`m`$ is odd or $`\equiv 2 \pmod 4`$; the part with $`4 \mid m`$ does not enter. $`\sqrt6 - \sqrt2 = 4 \sin(\pi/12)`$ weights the second part and the constant, which is otherwise $`\theta_3(\sqrt{-3})`$. $`\varepsilon`$ is $`\pm 1`$ at $`p \equiv 1 \pmod{12}`$ and $`\pm i`$ at $`p \equiv 5 \pmod{12}`$. $`I(2p) = J(2p)`$ at 222 of the 2,374 primes $`p \equiv 1 \pmod{12}`$ below 100,000, and at no $`p \equiv 5 \pmod{12}`$. $`\sqrt p\, c(p)`$ is below $`10^{-8}\sqrt p`$ from $`p = 17`$ on, and its second term below $`10^{-35}`$.
- The weight came from the rank of the class sums at the zeros of $`I(2p) - J(2p)`$, and holds to 30 digits at $`p = 181`$, a zero. The sign came from a table: at the primes below 6,000, $`\varepsilon`$ divided by the sign of (32) is fixed by $`p \bmod 24`$, $`\mu \bmod 8`$, $`\chi(2)`$ and $`\chi(3)`$, in 32 cells with no cell mixed. Rosu writes $`L(1)`$ of $`y^2 = x^3 + 16D^2\alpha^3`$ over $`\mathbb{Q}(\omega)`$ as the square of a trace over a ring class field, with $`(D, 6\alpha) = 1`$. $`E^{(-2p)}`$ is $`y^2 = x^3 - 8p^3`$, and $`v_2(8p^3) = 3`$ while $`v_2(16D^2\alpha^3) = 4`$, so it is not among them. No source found gives (35).
- In (36), the sum is the first sum of (35), $`\pm`$ is the sign of (32), $`c_2`$ is as in (29), $`\theta_2(z) = \sum_k e^{\pi i (k + 1/2)^2 z} = 2\, \theta_{1/2}(z)`$, and $`(2/p) = \pm 1`$. By (29), $`J(p) - 2K(p)`$ gives $`L(E^{(p)}, 1)`$. Like (32) and (35), (36) holds at split and inert $`p`$; at inert $`p`$, (9) has no CM point. As (36) and (32) share their sign, the ratio of their sums has none. With (35), the second sum of (35) is a combination of $`J(p) - 2K(p)`$ and $`I(2p) - J(2p)`$. The term $`\zeta_8 \sqrt p\, \theta_{1/2}(p\sqrt{-3})`$ is below $`10^{-8}\sqrt p`$ from $`p = 17`$ on, and equals $`\zeta_8`$ times the first term of $`\sqrt p\, c(p)`$ in (35).
- (36) came from the rank of the parts of $`\sum_n \chi(n^2+3)\, \theta_3\bigl(\tfrac{n + \sqrt{-3}}{Np}\bigr)`$, $`N = 1, 2, 4, 8`$, split by their index mod 8, at the 78 $`(p, \chi)`$ below 8,000 with $`J(p) = 2K(p)`$. The sparsest part that vanishes there is the one sum. Its unit, divided by the sign of (32), depends only on $`(2/p)`$ and $`\chi(2)`$. $`J(p) = 2K(p)`$ at 253 of the 2,374 primes $`p \equiv 1 \pmod{12}`$ below 100,000. At $`p \equiv 5 \pmod{12}`$, $`J(p) - 2K(p)`$, $`I(p) - J(p)`$ and $`I(2p) - J(2p)`$ are $`\equiv 4 \pmod 8`$, by counting the orbits of sign changes, so none vanishes there. For $`J(p) - 2K(p)`$ this is the case $`M = p`$ of Cai, Chen and Liu's Theorem 1.3. No source found gives (36).
- In (39), $`\psi`$ is the Hecke character of $`y^2 = x^3 + 1`$ over $`\mathbb Q(\omega)`$, $`\psi((\alpha)) = \alpha`$ for $`\alpha \equiv 1 \pmod{2\sqrt{-3}}`$, and $`\Omega`$ is its real period, as in (29). $`s_\chi = 1, \sqrt3, \sqrt2, \sqrt6`$ for $`\chi = 1, (-4/\cdot), (8/\cdot), (-8/\cdot)`$. $`\psi^{2k-1} \otimes \chi`$ has weight $`p + 1`$ and level 36, 144 or 576, and $`X_\chi(p)`$ is rational, with denominator a product of powers of 2 and 3. $`c_2`$ is as in (29).
- By (29) the fractions are $`\sqrt p\, L(E^{(p)}, 1)/\Omega`$, $`\sqrt3 \sqrt p\, L(E^{(-p)}, 1)/\Omega`$ and $`\sqrt3 \sqrt{2p}\, L(E^{(-2p)}, 1)/\Omega`$, the last twice. So each line pairs $`\chi`$ with the twist by $`\chi \cdot ((-1)^{(p-1)/2} p/\cdot)`$: $`p`$, $`-p`$, $`-2p`$ and $`-2p`$. These are the prime twists with $`L(1) \ne 0`$.
- (39) holds at split and inert $`p`$, and $`p \mid X_\chi(p)`$ exactly where its count vanishes. At $`p \equiv 3 \pmod 4`$ it gives $`I(2p) - J(2p)`$ up to sign. There (32)–(36) have no quartic character.
- (39) came from fitting $`X_\chi(p)`$ over the square of the count mod $`p`$ in each class of $`p \bmod 24`$, at the primes below 420, against $`\pm 2^{at} 3^{bt}`$ times fractions with denominators up to 64. Each line has one fit for all its classes. Nomoto (§2.1) relates $`L(1)`$ of $`y^2 = x^3 + px`$ mod $`p`$ to $`L(\psi^{2k-1}, k)`$ in this way, through $`p`$-adic L-functions at split $`p`$, and Goto does so for the cubic twists of $`y^2 = x^3 + 1`$. No source found gives (39).
- In (40), $`T_{\eta^3}`$ is taken at $`m = (p-3)/4`$, so $`(\partial^m \eta^3)^2`$ has weight $`p = 2k - 1`$, as $`\psi^{2k-1}`$ does. $`u(m)`$ is an integer. Of the ten products of three of $`\theta_2, \theta_3, \theta_4`$, only $`\eta^3`$ has $`p \mid T_m`$ at all the zeros of $`I(2p) - J(2p)`$, and it has it nowhere else. The constant came from a search over $`c\, (a/b)^m`$ with $`|a|, b \le 64`$. No source found gives $`u(m)`$; OEIS has no entry.
- (40) is the analog of (12), which gives $`I(2p) - J(2p) = \pm 8 M'_p`$ at $`p \equiv 1 \pmod{12}`$ from $`T_{\theta_3}(\sqrt{-3})`$. (40) holds at split $`p \equiv 7`$ and inert $`p \equiv 11 \pmod{12}`$. $`I(2p) - J(2p) \equiv 0 \pmod 8`$ at every $`p \equiv 3 \pmod 4`$ below 20,000, with half of them $`\equiv 8 \pmod{16}`$. So at inert $`p`$ the sign in the second line is the 2-adic level. In that line $`a`$ is the squarefree part of $`\tfrac12 (3 - (2p/3))\, 3^{m+1}`$: 1 or 3 at $`p \equiv 11`$, 2 or 6 at $`p \equiv 7 \pmod{12}`$, as $`m`$ is odd or even. At split $`p \equiv 7 \pmod{12}`$, $`p = h^2 + 3v^2`$ with $`h \equiv 1 \pmod 3`$ as in (26), and $`h`$ is even. Both signs came from a search over products of up to three bits.
- In (42), $`X_\chi(k)`$ is that of (39) at every $`k`$. Its value is 0 at the other parity of $`k`$, but for $`\chi = 1`$ at $`k \equiv 2 \pmod 6`$, where $`\psi^{2k-1}`$ has conductor $`\sqrt{-3}`$ and the $`L`$ of the law is imprimitive. For $`\chi = 1`$ it is also 0 at $`k \equiv 5 \pmod 6`$, where the root number is $`-1`$. So (42) gives every central value of $`\psi^{2k-1} \otimes \chi`$ for the four $`\chi`$ of (39), as RVZ do for $`\psi^{2k-1}`$ over $`\mathbb Q(\sqrt{-7})`$. $`X_{-4}`$ takes $`\theta_3`$ at $`z_3`$, as RVZ take $`\theta_{1/2}`$ at $`z_7`$.
- Only $`\chi = 1`$ takes two thetas. $`g(m)`$ is an integer at $`m \equiv 0`$ and an integer times $`1 + \sqrt3`$ at $`m \equiv 1 \pmod 3`$. So $`6 X_1(2m+1)`$ is a square at $`m \equiv 0`$, and twice a square at $`m \equiv 1`$.
- At $`k = (p+1)/2`$, (42) with (39) gives $`(J(p) - 2K(p))^2`$, $`(I(p) - J(p))^2`$ and $`(I(2p) - J(2p))^2`$ mod $`p`$ from these Taylor coefficients. The last is (12) at $`p \equiv 1 \pmod{12}`$, and (40) at $`p \equiv 3 \pmod 4`$.
- (42) came from (39): mod $`p`$ the counts there are the Taylor coefficients of (12) and (40), so $`X_\chi(k)`$ was compared with their squares at every $`k`$. $`\theta_3`$ at $`z_3`$, and $`\theta_2`$, $`\theta_4`$ at $`\sqrt{-3}`$, came from a search over $`\theta_2, \theta_3, \theta_4`$, $`\eta^3`$ and the products of two thetas at six CM points of $`\mathbb Q(\sqrt{-3})`$. The search was for squares in a geometric ratio to $`X_\chi(2m+1)`$, and for zeros at $`m \equiv 2 \pmod 3`$.
- Rodriguez Villegas's paper on the Taylor coefficients treats $`\mathbb Q(\sqrt{-l})`$ with $`l = 11, 19, 43, 67, 163`$; RVZ treat $`l = 7`$. Neither treats $`l = 3`$ or twists by $`\chi`$. No source found gives (42).
- In (46), $`\mu`$ is either primary prime of norm $`p`$ and $`\mu^*`$ is as in (32), and $`r \equiv i \bmod \mu`$, so $`r \equiv -\mu_1/\mu_2 \pmod p`$. $`p = h^2 + 3v^2`$ with $`h \equiv 1 \pmod 3`$, as in (26), and $`v \gt 0`$. All three lines hold at both $`\mu`$. $`\Lambda_1^2 \equiv 2\, (3 - (p/3))\, (2/p)\, 3^m`$, so up to sign (46) is (39) with (42). With (32) it relates $`B_3(1, p)`$ to $`v(m)`$ mod $`p`$, as (17) relates $`B(1, p)`$ to $`B(2m+1)`$ over $`\mathbb Q(\sqrt{-7})`$.
- (12) gives $`2M'_p`$ from $`s(m)`$ mod a prime of $`\mathbb Z[\omega]`$, at $`p \equiv 1 \pmod{12}`$ only. The second line of (46) holds at $`p \equiv 5 \pmod{12}`$ too, where $`p`$ is inert in $`\mathbb Z[\omega]`$. At $`p \equiv 1 \pmod{24}`$ the third line is (11) with (28): $`(-3)^{(p-1)/8} \equiv (-1)^{\lfloor p/8 \rfloor}\, \Delta_3(\mu)\, \tfrac32\, 6^m \Lambda_3 \pmod p`$ at all 4,424 $`(p, \mu)`$ below 200,000. At $`p \equiv 5 \pmod{12}`$, $`\Lambda_3`$ is rational and the sign is $`(-1)^{\lfloor p/8 \rfloor}`$, the $`\varepsilon`$ of (38).
- $`\Delta`$ and $`\Delta_3`$ came from searches over products of up to three bits and Legendre symbols of $`p`$, $`\mu_1`$, $`\mu_2`$, $`h`$, $`v`$ and the count, at the primes below 3,000 and 6,000.
