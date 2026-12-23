# Proof: law (191) at odd $`m`$ from Theorem C of Gross, Kohnen and Zagier, at $`d = 11`$ and 19, and up to one sign at 43 and 67

The statement is on [inert-2.md](../docs/inert-2.md), and the notation is on [notation.md](../docs/notation.md). The finite steps are in [inert_191_proof.py](../laws/inert_191_proof.py), output in [inert_191_proof.txt](../results/inert_191_proof.txt). The forms $`g_\pm`$ and their level $`4d^2`$ are those of [inert-190.md](inert-190.md). [GKZ] is Gross, Kohnen and Zagier, *Heegner points and derivatives of $`L`$-series. II*, [Math. Ann. 278 (1987), 497–562](https://doi.org/10.1007/BF01458081), and [SZ] is Skoruppa and Zagier, *Jacobi forms and a certain space of modular forms*, [Invent. Math. 94 (1988), 113–146](https://doi.org/10.1007/BF01394347). Page numbers are those of the journals.

Let $`d`$ be one of 11, 19, 43, 67, 163, $`N = d^2`$, $`E`$ the curve of conductor $`N`$ of (190) with complex multiplication by $`\mathbb Z[(1 + \sqrt{-d})/2]`$, $`f`$ its newform, $`P`$ the generator of $`E(\mathbb Q) = \mathbb Z P`$ that `inert_heegner.py` uses, and $`g_+`$ that of [inert_weighted.py](../laws/inert_weighted.py). Let $`\mathcal M_d`$ be the set of odd $`m`$ with $`d \nmid m`$ and $`(-m/d) = 1`$. Then $`m \equiv 3 \pmod 4`$, and $`m`$ is fundamental or not. For $`m \in \mathcal M_d`$ let $`n(m)`$ be the integer with $`y_{-m} = n(m) P`$, where $`y_{-m}`$ is that of (191).

**Theorem.**

- At $`d = 11`$ and 19, $`y_{-m} = -2\, g_+(m)\, P`$ for every $`m \in \mathcal M_d`$.
- At $`d = 43`$ and 67, $`y_{-m} = s_C\, g_+(m)\, P`$ for every $`m \in \mathcal M_d`$ of class $`C = m \bmod 8 \in \{3, 7\}`$, with real constants $`s_3`$ and $`s_7`$. Each is one value $`n(m_0)/g_+(m_0)`$, found in the table of section 4. The data give $`s_3 = s_7 = 2`$ at $`d = 43`$ and $`-2`$ at $`d = 67`$. That $`s_3 = s_7`$ needs (W1) below, and is not proved there.
- At $`d = 163`$ the proof gives the form $`H`$ of section 2, and nothing more.

The sign depends on $`P`$ and on the sign of $`g_+`$, each fixed by the scripts. Here $`P = (4, 5)`$, $`(0, 9)`$, $`(17, 0)`$, $`(201/4, 63/8)`$ and $`(850, 68)`$ at $`d = 11`$, 19, 43, 67 and 163.

The proof has four parts. Theorem C turns $`y_{-m}`$ into a coefficient of a Jacobi form (section 1). That form gives a form $`H`$ of weight 3/2, level $`4d^2`$ and trivial character with the Hecke eigenvalues of $`E`$ (section 2). $`H`$ is a multiple of $`g_+`$ if one space is a line (section 3). The multiple is fixed by one $`m`$ (section 4).

## 1. Theorem C at $`N = d^2`$

**Statement.** [GKZ] Theorem C (p. 503): for a normalized newform $`f \in S_2(\Gamma_0^*(N))`$, the $`f`$-component of $`y^*_{D,r}`$ in $`J^*(\mathbb Q) \otimes \mathbb R`$, for $`(D, 2N) = 1`$, is $`c\bigl(\tfrac{r^2 - D}{4N}, r\bigr)\, y_f`$, with $`c(n, r)`$ the coefficients of a Jacobi form $`\phi_f \in J_{2,N}`$ with the Hecke eigenvalues of $`f`$ and $`y_f`$ independent of $`D`$ and $`r`$. Here $`J^*`$ is the Jacobian of $`X_0^*(N) = X_0(N)/w_N`$ and $`D`$ is a negative fundamental discriminant that is a square mod $`4N`$ (p. 499), $`r^2 \equiv D \pmod{4N}`$. The statement holds also for $`D = D_0 m^2`$ with $`D_0`$ as above and $`(m, N) = 1`$ and $`D`$ prime to $`2N`$ (p. 558, (2) and the lines after it, by induction on $`m`$ from $`T_m y^*_{D_0,r}`$, the formula (3) of p. 542 and the same formula for $`T_m`$ on $`J_{2,N}`$, [SZ] p. 119 (5)).

**Hypotheses at $`E`$.** Each is checked by [inert_191_proof.py](../laws/inert_191_proof.py) `--step hyp`, which also reports the Atkin–Lehner sign of PARI's newforms at $`d \le 43`$.

1. $`f`$ is a newform of level $`d^2`$ with rational coefficients, and $`E`$ has conductor $`d^2`$ and $`j`$-invariant that of $`\mathbb Q(\sqrt{-d})`$ (PARI, exact).
2. The root number of $`E`$ is $`-1`$ (`ellrootno`, exact). The sign of the functional equation of $`f`$ is $`-w`$ for $`f \vert W_N = w f`$ (GKZ p. 502, p. 526), so $`w = +1`$. As $`d`$ is prime, the Atkin–Lehner involutions of $`\Gamma_0(d^2)`$ are $`1`$ and $`W_N`$. So $`f \in S_2(\Gamma_0^*(d^2))`$. At $`d = 11`$, 19 and 43 PARI's `mfatkineigenvalues` gives $`w = +1`$ for the newform with the coefficients of $`E`$.
3. For $`m \in \mathcal M_d`$, $`D = -m = D_0 f_0^2`$ with $`D_0`$ odd and fundamental, $`f_0`$ odd and prime to $`d`$. $`D_0`$ is a square mod 4 as $`D_0 \equiv 1 \pmod 4`$, and mod $`d^2`$ by Hensel's lemma, as $`(D_0/d) = 1`$ and $`d \nmid D_0`$. So $`D_0`$ is a square mod $`4N`$, and $`(D, 2N) = 1`$. The classes $`r \bmod 2N`$ with $`r^2 \equiv D \pmod{4N}`$ are $`\pm \beta`$ with $`r`$ odd, two distinct classes. Theorem C and p. 558 apply to every $`m \in \mathcal M_d`$.
4. The divisor $`P_{D,r}`$ of [GKZ] p. 499 and p. 541 is the sum of the points $`\tau`$ of $`\mathfrak H / \Gamma_0(N)`$ with $`a N \tau^2 + b \tau + c = 0`$, $`a \gt 0`$, over all forms $`[aN, b, c]`$ of discriminant $`D`$ with $`b \equiv r \pmod{2N}`$, primitive or not, with multiplicity $`1/e`$, $`e = \lvert \mathrm{Aut}(x)/\pm 1 \rvert`$, and $`y_{D,r} = P_{D,r} - H(D)(\infty)`$. This is the sum of `heegner_forms` over the conductors $`f^2 \mid m`$ in `trace`, where $`\beta`$ is the repo's $`B`$ and $`\tau_Q = (-B + \sqrt{-m})/2A`$ is the root. The weights of the script are 1/3 and 1/2 at the primitive discriminants $`-3`$ and $`-4`$, where $`e = 3`$ and 2, and 1 elsewhere. The script checks that they add up to the Hurwitz class number $`H(m)`$, the degree of $`P_{D,r}`$ (p. 542), at all odd $`m \lt 400`$ of $`\mathcal M_d`$ for each $`d`$.

**The image in $`E(\mathbb Q) \otimes \mathbb R`$.** Let $`\varphi : X_0(N) \to E`$ be the modular parametrization with $`\varphi(i\infty) = 0`$, $`\varphi(\tau) = \sum a_n q^n/n`$. The script checks, at three $`\gamma \in \Gamma_0(N)`$ for each $`d`$, that $`\varphi(\gamma\tau) - \varphi(\tau)`$ lies in the period lattice of $`E`$ to $`10^{-60}`$ (so the series is the parametrization with Manin constant 1: data).

- $`\varphi(0) = L(E, 1) = 0`$, by $`\varphi(0) = 2\pi \int_0^\infty f(it)\, dt`$ and the root number. As $`f \vert W_N = f`$, $`w_N^*(f\, d\tau) = f\, d\tau`$, so $`\varphi \circ w_N - \varphi`$ is constant, equal to $`\varphi(w_N \infty) - \varphi(\infty) = \varphi(0) = 0`$. So $`\varphi \circ w_N = \varphi`$.
- Put $`y_{-m} = \varphi_*(y_{D,r}) = \sum \varphi(\tau_Q)/u_Q`$, as $`\varphi(\infty) = 0`$. [GKZ] p. 542: $`(P_{D,r})^c = P_{D,-r} = w_N(P_{D,r})`$ for the nontrivial automorphism $`c`$ of $`K`$, and $`P_{D,r}`$ is defined over $`K`$. So $`y_{D,-r} = w_N y_{D,r} + H(D)((0) - (\infty))`$, and $`\varphi_*(y_{D,-r}) = \varphi_*(y_{D,r})`$. Every $`\sigma \in \mathrm{Gal}(\overline{\mathbb Q}/\mathbb Q)`$ maps $`y_{D,r}`$ to $`y_{D,\pm r}`$, so $`y_{-m} \in E(\mathbb Q) = \mathbb Z P`$: $`y_{-m} = n(m) P`$, and $`-\beta`$ gives the same point as $`\beta`$, which [inert_heegner.py](../laws/inert_heegner.py) checks by computation.
- Let $`\pi : X_0(N) \to X_0^*(N)`$, $`\psi = \varphi_* \circ \pi^* : J^* \to E`$, defined over $`\mathbb Q`$. Then $`\psi \circ T_\ell = a_\ell \psi`$ for $`\ell \nmid N`$: $`\varphi_* T_\ell - a_\ell \varphi_*`$ pulls the invariant differential back to $`(T_\ell^* - a_\ell) f\, d\tau = 0`$, so it is zero. As $`\pi^* \pi_* = 1 + w_N`$ on $`J`$, $`\psi(y^*_{D,r}) = \varphi_*(y_{D,r} + w_N y_{D,r}) = 2 y_{-m}`$.
- The Hecke algebra of the $`T_\ell`$, $`\ell \nmid N`$, is semisimple on $`S_2(\Gamma_0^*(N))`$, and $`f`$ is the only form there with its eigenvalues (multiplicity one). Let $`e_f`$ be the idempotent for $`f`$, so that $`(y^*)_f = e_f y^*`$. As $`\psi \circ e_f = \psi`$, $`\psi(y^*_{D,r}) = \psi((y^*_{D,r})_f) = c(n, r)\, \psi(y_f)`$.

Let $`t_f \in \mathbb R`$ with $`\psi(y_f) = 2 t_f P`$ in $`E(\mathbb Q) \otimes \mathbb R = \mathbb R P`$. As $`E(\mathbb Q) = \mathbb Z P`$ has no torsion, $`\mathbb Z P \to \mathbb R P`$ is injective, and

```math
n(m) = c\bigl(\tfrac{r^2 + m}{4N}, r\bigr)\, t_f \quad \text{for every } m \in \mathcal M_d. \tag{1.1}
```

Here $`c(n, r)`$ is the coefficient of $`\phi_f`$. It is a cusp form: $`\phi_f`$ has the eigenvalues of the cusp form $`f`$, and the Eisenstein Jacobi forms have those of $`1 + \ell`$. $`\phi_f`$ has real coefficients, and $`\phi_f`$ is unique up to a scalar ([GKZ] p. 500, [SZ] p. 120 Theorem 5). The product $`\kappa t_f`$ is independent of the scalar $`\kappa`$ of $`\phi_f`$.

## 2. The Jacobi form gives a form of weight 3/2 and level $`4d^2`$

Write $`\phi_f = \sum c(n, r) q^n \zeta^r`$, where $`c(n, r)`$ depends on $`r^2 - 4Nn`$ and $`r \bmod 2N`$ only, and $`c(n, -r) = c(n, r)`$ (the law of [GKZ] p. 499 at $`-I`$, $`k = 2`$). Its theta decomposition is

```math
\phi_f(\tau, z) = \sum_{\mu \bmod 2N} h_\mu(\tau)\, \theta_\mu(\tau, z), \quad \theta_\mu = \sum_{r \equiv \mu\ (2N)} q^{r^2/4N} \zeta^r, \quad h_\mu(\tau) = \sum_{D \equiv \mu^2\ (4N)} c_\mu(D)\, q^{-D/4N},
```

with $`D = r^2 - 4Nn \lt 0`$. Let

```math
H(\tau) = \sum_\mu h_\mu(4N\tau) = \sum_{m \ge 1} b(m)\, q^m, \quad b(m) = \sum_{\mu \bmod 2N,\ \mu^2 \equiv -m\ (4N)} c_\mu(-m).
```

**Proposition 1.** $`H \in S_{3/2}(\Gamma_0(4N), 1)`$, in the convention of [inert-190.md](inert-190.md): $`H(\gamma\tau) = j(\gamma, \tau)^3 H(\tau)`$ with $`j(\gamma, \tau) = \theta(\gamma\tau)/\theta(\tau)`$, $`\theta = \sum q^{n^2}`$, holomorphic and zero at every cusp.

*Proof.* Write $`\theta(\gamma\tau) = v(\gamma)(c\tau + \delta)^{1/2} \theta(\tau)`$ on $`\Gamma_0(4)`$, with the principal branch, $`v(\gamma) = \varepsilon_\delta^{-1}(c/\delta)`$ and $`v^4 = 1`$ (the formula of Lemma ($`U(4)`$) of [inert-190.md](inert-190.md)).

(a) For $`\gamma = \left(\begin{smallmatrix} a & b \\ c & \delta \end{smallmatrix}\right) \in \mathrm{SL}_2(\mathbb Z)`$ there is a matrix $`\rho(\gamma)`$ with

```math
\theta_\mu(\gamma\tau, \tfrac{z}{c\tau + \delta}) = (c\tau + \delta)^{1/2}\, e\bigl(\tfrac{Ncz^2}{c\tau + \delta}\bigr) \sum_\nu \rho(\gamma)_{\mu\nu}\, \theta_\nu(\tau, z).
```

For $`T`$ it is $`\mathrm{diag}(e(\mu^2/4N))`$. For $`S`$ it is $`(2Ni)^{-1/2} (e(-\mu\nu/2N))`$, by Poisson summation (the script checks this formula at $`N = 3, 5, 9`$ to $`3 \cdot 10^{-10}`$, and fails with $`e(+\mu\nu/2N)`$). The $`\theta_\nu(\tau, z)`$ are linearly independent in $`z`$, so $`\rho(\gamma)`$ is unique, $`\rho(\gamma_1 \gamma_2) = \pm \rho(\gamma_1) \rho(\gamma_2)`$, and every $`\rho(\gamma)`$ is unitary.

(b) Comparing the two sides of the law of $`\phi_f`$ gives $`h(\gamma\tau)^{\mathsf T} \rho(\gamma) = (c\tau + \delta)^{3/2} h(\tau)^{\mathsf T}`$, with $`(c\tau + \delta)^{3/2} = (c\tau + \delta)^2 / (c\tau + \delta)^{1/2}`$ and $`h = (h_\mu)`$.

(c) Let $`\vartheta(w, z) = \sum_n e(n^2 w + nz)`$, so that $`\sum_\mu \theta_\mu(\tau', z) = \vartheta(\tau'/4N, z)`$. For $`\gamma \in \Gamma_0(4)`$,

```math
\vartheta(\gamma w, \tfrac{z}{cw + \delta}) = v(\gamma)(cw + \delta)^{1/2}\, e\bigl(\tfrac{cz^2}{4(cw + \delta)}\bigr)\, \vartheta(w, z).
```

Both sides are entire in $`z`$. Under $`z \mapsto z + cw + \delta`$ and $`z \mapsto z + 2(aw + b)`$ they get the same factors (the first uses $`4 \mid c`$, the second $`\delta a - bc = 1`$ and $`e(ab) = 1`$), and by the triple product the zeros of both are the simple zeros $`\tfrac12 + w + \mathbb Z + 2w\mathbb Z`$, as $`c \equiv 0 \pmod 4`$ and $`a, \delta`$ are odd. So the quotient is an elliptic function without poles, a constant, equal to its value at $`z = 0`$. The script checks the identity at 40 random $`\gamma`$ and $`z`$ to $`10^{-13}`$, and fails with $`e(-\cdot)`$.

(d) Let $`\gamma \in \Gamma_0(4N)`$ and $`\tilde\gamma = \left(\begin{smallmatrix} a & 4Nb \\ c/4N & \delta \end{smallmatrix}\right) \in \mathrm{SL}_2(\mathbb Z)`$, so that $`\tilde\gamma(4N\tau) = 4N\gamma\tau`$ and $`(c/4N)(4N\tau) + \delta = c\tau + \delta`$. Sum (a) over $`\mu`$ at $`\tau' = 4N\tau`$ and compare with (c): the $`z`$-factors agree, as $`N \cdot c/4N = c/4`$, so by independence $`u^{\mathsf T} \rho(\tilde\gamma) = v(\gamma) u^{\mathsf T}`$ for $`u = (1, \dots, 1)^{\mathsf T}`$. By unitarity $`\rho(\tilde\gamma)^{-1} u = \overline{v(\gamma)}\, u`$. By (b),

```math
H(\gamma\tau) = u^{\mathsf T} h(\tilde\gamma\, 4N\tau) = (c\tau + \delta)^{3/2}\, h(4N\tau)^{\mathsf T} \rho(\tilde\gamma)^{-1} u = v(\gamma)^{-1} (c\tau + \delta)^{3/2} H(\tau).
```

As $`v^4 = 1`$, $`v^{-1} = v^3`$, and $`j(\gamma, \tau)^3 = v^3 (c\tau + \delta)^{3/2}`$. So $`H`$ has trivial character.

(e) Cusps: for $`g \in \mathrm{SL}_2(\mathbb Z)`$ write $`\left(\begin{smallmatrix} 4N & 0 \\ 0 & 1 \end{smallmatrix}\right) g = g' \left(\begin{smallmatrix} \alpha & \beta \\ 0 & \delta' \end{smallmatrix}\right)`$ with $`g' \in \mathrm{SL}_2(\mathbb Z)`$. Then $`H \vert g`$ is a unitary combination of the $`h_\nu((\alpha\tau + \beta)/\delta')`$, which have only positive exponents, as $`\phi_f`$ is a cusp form. $`\square`$

The script checks (d) on actual Jacobi forms: for $`E_{4,1} \vert V_N`$, $`N = 1, 9, 2, 3`$, the series $`H`$ of weight 7/2 satisfies $`H(\gamma\tau) = v(\gamma)^{-1} (c\tau + \delta)^{7/2} H(\tau)`$ at $`\gamma \in \Gamma_0(4N)`$ with $`\delta = 1, 5, 7, 11, \dots`$ and $`\tau = (-\delta + i)/4N`$, to $`3 \cdot 10^{-13}`$ (control: with $`v(\gamma)`$ in place of $`v(\gamma)^{-1}`$ the error is 2). The same step checks the Hecke relation of Proposition 2 at $`k = 4`$ on $`E_{4,1}`$, $`\ell = 2, 3, 5`$, $`-400 \lt D \lt 0`$.

**Coefficients.** Let $`m \equiv 0, 3 \pmod 4`$. If $`(-m/d) = -1`$ there is no $`\mu`$, and $`b(m) = 0`$. If $`d \nmid m`$ and $`(-m/d) = 1`$ there are two classes $`\pm\mu`$ (for $`m \equiv 3`$ with $`\mu`$ odd, for $`m \equiv 0`$ with $`\mu = 2\mu'`$, $`\mu'^2 \equiv -m/4 \pmod{d^2}`$), and $`c_{-\mu} = c_\mu`$, so

```math
b(m) = 2\, c(-m), \quad c(-m) := c_\mu(-m) = c\bigl(\tfrac{\mu^2 + m}{4N}, \mu\bigr), \quad m \equiv 0, 3\ (4),\ d \nmid m,\ (-m/d) = 1. \tag{2.1}
```

So $`H`$ is supported on $`m \equiv 0, 3 \pmod 4`$ with $`(-m/d) \ne -1`$ (the terms with $`d \mid m`$ have $`d^2 \mid m`$).

**Proposition 2.** $`T(\ell^2) H = a_\ell(E) H`$ for every prime $`\ell \nmid 2d`$, where $`T(\ell^2)`$ acts by $`b(m) \mapsto b(\ell^2 m) + (-m/\ell)\, b(m) + \ell\, b(m/\ell^2)`$.

*Proof.* $`\phi_f`$ has the eigenvalues of $`f`$ for $`T_\ell`$, $`\ell \nmid N`$ ([GKZ] p. 500, [SZ] Theorem 5). [SZ] p. 119 (5), at $`k = 2`$ and a prime $`\ell`$, gives the coefficients of $`\phi_f \vert T_\ell`$:

```math
c^*(\Delta, r) = c(\ell^2\Delta, \ell r) + \bigl(\tfrac{\Delta}{\ell}\bigr) c(\Delta, r) + \ell\, c(\Delta/\ell^2, r/\ell),
```

the last term present when $`\ell^2 \mid \Delta`$. The values of $`\chi_\Delta`$ are those of p. 119: $`\chi_\Delta(\ell) = (\Delta/\ell)`$ and $`\chi_\Delta(\ell^2) = \ell`$ when $`\ell^2 \mid \Delta`$, so $`a^{k-2} \chi_\Delta(a) = 1, (\Delta/\ell), \ell`$ at $`a = 1, \ell, \ell^2`$. As $`\ell`$ is odd and prime to $`N`$, $`\mu \mapsto \ell\mu`$ is a bijection from the roots of $`\mu^2 \equiv -m \pmod{4N}`$ in $`\mathbb Z/2N`$ onto those for $`-\ell^2 m`$, and $`\mu \mapsto \mu/\ell`$ from those for $`-m`$ onto those for $`-m/\ell^2`$. Summing over $`\mu`$ gives $`H \vert T(\ell^2) = a_\ell H`$. $`\square`$

At $`\ell = 2`$ the same sum gives, as $`a_2 = 0`$ ($`2`$ is inert in $`K`$), for odd $`m`$:

```math
b(4m) = -\bigl(\tfrac{-m}{2}\bigr) b(m), \quad \text{that is } +b(m) \text{ at } m \equiv 3 \pmod 8, \ -b(m) \text{ at } m \equiv 7 \pmod 8. \tag{2.2}
```

(Here $`\mu \mapsto 2\mu`$ is injective on the odd roots of $`-m`$ and onto the even roots of $`-4m`$.) The form $`g_+`$ has the same property at all odd $`m \le 375`$ with $`g_+(m) \ne 0`$ at $`d = 11`$ and 19 (32 and 35 values, step `space`), and (2.2) is the reason that the next section needs more than Waldspurger's formula.

## 3. $`H`$ is a multiple of $`g_+`$

Let $`V_d`$ be the space of $`h \in S_{3/2}(\Gamma_0(4d^2), 1)`$ with $`T(p^2) h = a_p(E) h`$ for $`p = 3, 5`$, and

```math
W_d = \{ h \in V_d : h(m) = 0 \text{ unless } m \equiv 0, 3\ (4) \text{ and } (-m/d) \ne -1 \}.
```

By Propositions 1 and 2 and (2.1), $`H \in W_d`$. By [inert-190.md](inert-190.md) $`g_+ \in W_d`$: $`g_+`$ is a cusp form of level $`4d^2`$ with $`T(p^2) = a_p`$ at every $`p \nmid 2d`$, and it is supported on $`m \equiv 0, 3 \pmod 4`$ and $`(-m/d) = 1`$.

**What the proof needs.**

> **(W1)** $`W_d = \mathbb C\, g_+`$.

At $`d = 11`$ and 19, $`\dim V_d = 4`$ and $`V_d = \langle g_\pm, g_\pm \vert U(4) \rangle`$ (the four forms lie in $`V_d`$, $`g_\pm \vert U(4)`$ by the lemma ($`U(4)`$) of [inert-190.md](inert-190.md), and have rank 4; step `space`). The condition on $`m`$ mod 4 removes $`g_\pm \vert U(4)`$, and the class removes $`g_-`$. The same description of $`V_d`$ at other $`d`$ would give (W1), but nothing proves it there.

**At $`d = 11`$ and 19, (W1) is a theorem.** PARI's `mfinit([4d^2, 3/2], 1)` has $`\dim S_{3/2}(\Gamma_0(4d^2)) = 20`$ and 72. In it, $`V_d`$ has dimension 4 in both. Its subspace on which the coefficients at all $`m \le 1500`$ with $`m \equiv 1, 2 \pmod 4`$ or $`(-m/d) = -1`$ vanish has dimension 1, and is spanned by $`g_+`$ of `inert_weighted.py` (step `space`). A form of $`W_d`$ lies in that subspace, so $`W_d \subset \mathbb C g_+`$. Controls, on the same space at $`d = 11`$:

| conditions on $`h \in V_d`$ | dimension |
|---|---|
| $`m \equiv 0, 3 \pmod 4`$ and $`(-m/d) \ne -1`$ | 1 |
| $`m \equiv 0, 3 \pmod 4`$ only | 2 |
| $`(-m/d) \ne -1`$ only | 2 |

The 2-dimensional space with the class condition is spanned by $`g_+`$ and $`g_+ \vert U(4)`$, and on odd $`m`$ the second has the sign pattern of (2.2): the other sign of $`g_+`$ on $`m \equiv 7 \pmod 8`$. Waldspurger's formula cannot tell $`g_+`$ from it, as both have the same squares; only the plus space can.

So $`H = \kappa_0 g_+`$ with $`\kappa_0 \in \mathbb R`$, and by (2.1)

```math
c(-m) = \tfrac12 \kappa_0\, g_+(m) \quad \text{for all } m \equiv 0, 3\ (4),\ d \nmid m,\ (-m/d) = 1, \qquad b(m) = 0 \text{ if } d \mid m. \tag{3.1}
```

With (1.1), at $`d = 11`$ and 19, $`n(m) = \tfrac12 \kappa_0 t_f\, g_+(m) =: s\, g_+(m)`$ for every $`m \in \mathcal M_d`$, with $`s`$ independent of $`m`$. In particular $`n(m) = 0`$ where $`g_+(m) = 0`$.

**At $`d = 43`$ and 67, up to one sign.** The eigenform argument of [inert-190.md](inert-190.md) (Step 3, weight 3/2, at $`d = 43`$ and 67) shows $`V_d \subset S_{3/2}(4d^2, f)`$, Waldspurger's space, where it needs only the level $`4d^2`$ and the trivial character. $`H`$ is in it by Propositions 1 and 2. Take $`m`$, $`m'`$ in $`\mathcal M_d`$ with the same class mod 8 and $`g_+(m') \ne 0`$. Then $`m/m'`$ is a square in $`\mathbb Q_2`$, and in $`\mathbb Q_d`$ as $`(-m/d) = (-m'/d)`$. Waldspurger's Corollaire 2 as stated in Step 4 of [inert-190.md](inert-190.md), for fundamental $`m`$, $`m'`$ gives $`h(m)^2 L(-m') \sqrt{m'} = h(m')^2 L(-m) \sqrt m`$ for $`h \in V_d`$, with $`L(-m) = L(f, \chi_{-m}, 1)`$. By (190), $`L(-m) \sqrt m`$ is a constant times $`g_+(m)^2`$ on the class, and $`g_+(m')^2 L(-m) \sqrt m = g_+(m)^2 L(-m') \sqrt{m'}`$. So $`h(m)^2 = (h(m')/g_+(m'))^2\, g_+(m)^2`$: $`h(m) = \pm a\, g_+(m)`$ with $`a`$ fixed by $`m'`$, and $`h(m) = 0`$ where $`g_+(m) = 0`$. Apply this to $`h + t g_+ \in V_d`$, $`t \in \mathbb R`$: if $`h(m) = \epsilon_m a\, g_+(m)`$ takes both signs on the class, $`\lvert a + t \rvert = \lvert -a + t \rvert`$ for all $`t`$, so $`a = 0`$. So there are $`a_3, a_7 \in \mathbb R`$ with $`H(m) = a_C\, g_+(m)`$ at the fundamental $`m \in \mathcal M_d`$ of class $`C`$, and by (1.1) $`n(m) = s_C\, g_+(m)`$ with $`s_C = \tfrac12 a_C t_f`$. For $`m = m_0 f_0^2 \in \mathcal M_d`$ not fundamental, $`f_0`$ odd, both $`c(-m)`$ and $`g_+(m)`$ obey the recursion of Proposition 2 and are determined by the values at the fundamental divisors, so $`n(m) = s_{m_0 \bmod 8}\, g_+(m)`$ with $`m \equiv m_0 \pmod 8`$.

Nothing in this argument links $`a_3`$ to $`a_7`$. (W1) does: if $`W_d = \mathbb C g_+`$ then $`a_3 = a_7`$. At $`d \ge 43`$ `mfinit` cannot compute $`V_d`$ (level 7,396 and above, [inert-190.md](inert-190.md), step `mftime`). The data of section 4 give $`s_3 = s_7`$ at $`d = 43`$ and 67.

**At $`d = 163`$**, Propositions 1 and 2 hold, but $`V_d \subset S_{3/2}(4d^2, f)`$ is not proved ([inert-190.md](inert-190.md), "At $`d = 163`$"), and neither is (W1).

## 4. The constant and the sign

From (1.1) and (3.1) at $`d = 11`$ and 19, or from the constants $`s_C`$ at 43 and 67, one $`m_0 \in \mathcal M_d`$ with $`g_+(m_0) \ne 0`$ in each class fixes $`s_C = n(m_0)/g_+(m_0)`$. [inert_191_proof.py](../laws/inert_191_proof.py) `--step data` computes $`y_{-m}`$ to 60 digits as a multiple of $`P`$ at every $`m \in \mathcal M_d`$, fundamental or not, below the bound of the table (13, 9, 15 and 16 of them not fundamental at $`d = 11`$, 19, 43 and 67). Each multiple is an integer to $`10^{-30}`$, and the table lists the least $`m_0`$ of each class.

| $`d`$ | $`P`$ | class | $`m_0`$ | $`y_{-m_0}`$ | $`g_+(m_0)`$ | $`s_C`$ | all $`m`$ of the class | $`y/g_+`$ |
|---|---|---|---|---|---|---|---|---|
| 11 | $`(4, 5)`$ | 3 | 35 | $`-2P`$ | 1 | $`-2`$ | 45, $`m \le 800`$ | $`-2`$ |
| 11 | $`(4, 5)`$ | 7 | 7 | $`2P`$ | $`-1`$ | $`-2`$ | 46, $`m \le 800`$ | $`-2`$ |
| 19 | $`(0, 9)`$ | 3 | 3 | $`2P`$ | $`-1`$ | $`-2`$ | 29, $`m \le 500`$ | $`-2`$ |
| 19 | $`(0, 9)`$ | 7 | 15 | $`2P`$ | $`-1`$ | $`-2`$ | 29, $`m \le 500`$ | $`-2`$ |
| 43 | $`(17, 0)`$ | 3 | 3 | $`2P`$ | 1 | 2 | 39, $`m \le 600`$ | 2 |
| 43 | $`(17, 0)`$ | 7 | 7 | $`-2P`$ | $`-1`$ | 2 | 34, $`m \le 600`$ | 2 |
| 67 | $`(201/4, 63/8)`$ | 3 | 3 | $`-2P`$ | 1 | $`-2`$ | 38, $`m \le 600`$ | $`-2`$ |
| 67 | $`(201/4, 63/8)`$ | 7 | 7 | $`-2P`$ | 1 | $`-2`$ | 36, $`m \le 600`$ | $`-2`$ |

So $`s_d = -2, -2, 2, -2`$ at $`d = 11, 19, 43, 67`$: **data**, in the sense that $`s_d`$ is one number found at one $`m_0`$ and then confirmed at the other $`m`$ of the table. The same table is the check of the theorem at those $`m`$. At $`d = 163`$ [inert_heegner.txt](../results/inert_heegner.txt) has $`y_{-m} = 2 g_+(m) P`$ at 150 values $`m \le 600`$, not rerun. $`P \mapsto -P`$ or $`g_+ \mapsto -g_+`$ flips the sign. The absolute value $`\lvert s_d \rvert = 2`$ is not derived: from Theorem C and the Gross–Zagier formula it is a statement on $`L'(E, 1)/(\Omega\, \hat h(P))`$, which is the Birch and Swinnerton-Dyer quotient for $`E`$.

Control, as in `--step data`: $`g_+`$ with the sign of $`m \bmod 8`$ (the pattern of $`g_+ \vert U(4)`$) fits $`y_{-m}`$ at 35 of the 70 nonzero values at $`d = 11`$, 23 of 46 at 19, 35 of 65 at 43 and 34 of 65 at 67: it fails at the other half, the class of $`m \equiv 7 \pmod 8`$.

## 5. What is left

| $`m`$ | $`d`$ | status |
|---|---|---|
| odd, $`d \nmid m`$, $`(-m/d) = 1`$, fundamental or not | 11, 19 | proved, with $`s_d`$ from one $`m`$ as data |
| the same | 43, 67 | proved up to $`s_3 = s_7`$, which needs (W1); each $`s_C`$ is data |
| the same | 163 | not proved: $`V_d \subset S_{3/2}(4d^2, f)`$ and (W1) are open |
| $`4 \mid m`$ | all | (3.1) holds at $`d = 11`$, 19, so the Jacobi coefficients are $`\tfrac12 \kappa_0 g_+(m)`$; (191) needs the geometric half below |
| $`d \mid m`$ | all | $`g_+(m) = 0`$ and $`b(m) = 0`$ by (3.1) at 11, 19; $`y_{-m}`$ is not defined as a Heegner point of $`X_0(d^2)`$ |

For $`4 \mid m`$, with the Jacobi side settled at $`d = 11`$ and 19, what is missing is $`(y^*_{D,r})_f = c(n, r)\, y_f`$ at $`D = -m`$ even. [GKZ] p. 558 says this is "doubtless true" if the conductor of $`D`$ is prime to $`N`$, and gives two ways to prove it: the main theorem of Gross–Zagier without $`(D, 2N) = 1`$, or Theorem B without $`(D_0, D_1) = 1`$ (Chapter III would need $`E_s(z, z')`$ over all forms, in place of the primitive ones, and Chapter IV the number of embeddings of non-primitive Clifford orders into Eichler orders). Two cases differ.

- $`m = 4 m'`$ with $`-m' \equiv 1 \pmod 4`$, $`D = D_0 \cdot 2^2 f_0^2`$ with $`D_0`$ odd: the induction on p. 558 uses $`T_m`$ with $`(m, N) = 1`$ only, and formula (3) of p. 542 has no condition on the parity of $`m`$, so $`m = 2`$ seems to give these $`D`$ from $`D_0`$. [GKZ] states the result for $`D`$ prime to $`2N`$, so that is a point to check in the text, not a claim here.
- $`m = 4n`$ with $`n \equiv 1, 2 \pmod 4`$ ($`D_0`$ even and fundamental): no reduction to odd $`D_0`$, so Theorem B at $`(D_0, D_1) \ne 1`$ or the Gross–Zagier formula at $`(D, 2N) \ne 1`$ is needed. The weighted count behind $`g_+`$ at these $`m`$ is the second class of the 16 of [inert-190.md](inert-190.md), $`g_+ \vert U(4)`$ at $`m = 4n`$.

## What the proof rests on

- [GKZ] Theorem C (p. 503), the extension of p. 558, the definitions and formula (3) of p. 541–542 and the existence and uniqueness of $`\phi_f`$ (p. 500). [SZ] p. 119 (5) and p. 120 Theorem 5. Read from the journal scans, as above.
- The transformation of $`\theta_\mu(\tau, z)`$ (Poisson summation, step `char` checks it numerically) and of $`\vartheta`$ (proved above, checked), and $`v_\theta^4 = 1`$ from the formula of [inert-190.md](inert-190.md).
- PARI at $`d = 11`$ and 19: `mfinit([4d^2, 3/2], 1)` and its Hecke matrices; `ellrootno`, `ellanalyticrank` ($`L'(E, 1) \ne 0`$ is numerical), `elltors`, `ellsaturation` for $`P`$, which is a generator of $`E(\mathbb Q)`$ as PARI's saturation of the Heegner point.
- At $`d = 43`$ and 67, the proof of (190) in [inert-190.md](inert-190.md), including Waldspurger's Corollaire 2 as stated there (not read here).
- The data of section 4: the integer $`n(m_0)`$, and $`s_3 = s_7`$ at $`d = 43`$ and 67.
- Lean: [Inert191.lean](../lean/ThetaLaws/Ternary/Inert191.lean) proves the finite and algebraic steps. Proposition 2's recursion fixes the coefficients at $`m = m_0 f_0^2`$ from those at the fundamental divisors, so two sequences that obey it and agree at the fundamental $`m`$ of a class agree on it. The relation of Waldspurger for $`h`$ and for $`h + g_+`$ gives $`H(m) = a_C\, g_+(m)`$ at the fundamental $`m`$ of a class (the two signs force $`a = 0`$). Section 4 follows: $`n(m) = s_C\, g_+(m)`$ with $`s_C = n(m_0)/g_+(m_0)`$, and one constant under (W1). Theorem C, Propositions 1 and 2, Waldspurger's Corollaire 2, (190) and (W1) are hypotheses, shown consistent at $`d = 11`$ with a model in which $`\varepsilon(\ell, m)`$ is not $`(-m/\ell)`$; a second model has $`s_3 \ne s_7`$, which is the remark of section 3. The row is on [lean-ternary.md](../docs/lean-ternary.md).

## Files

| step | what | time | peak memory |
|---|---|---|---|
| `hyp`, all five $`d`$ | hypotheses of section 1 | under 20 s each | 230 MB |
| `char` | section 2 checks | 9 s | 43 MB |
| `space`, $`d = 11, 19`$ | section 3, `mfinit` and the Hecke matrices of $`T(9)`$, $`T(25)`$ | 48 s, 933 s | 180, 1,046 MB |
| `data`, $`d = 11, 19, 43, 67`$ | section 4 | 5 s, 6 s, 233 s, 311 s | 103, 134, 660, 626 MB |

usage: `uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py [--step hyp|char|space|data] [--d ...]`.
