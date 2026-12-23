# Stretch: the constants $`a_{q_1}, a_{q_2}`$ of (259) from valuations

Notation of `proofs/inert-259.md`. This is open question 3 of the previous task: the analogue of Proposition 1 (the valuation of $`\alpha`$ at $`q`$ gives $`a_q`$) where the classes $`\xi_i`$ are not trivial at $`q`$. Claims are labeled **proved**, **data** (with the range) or **open**.

## Setting

For an entry take a basis $`(\xi, \xi')`$ of the plane $`P = \langle \xi_i, \xi_j \rangle`$ and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ and $`F_\xi = L(\sqrt\xi)`$. Theorem A holds for every such choice. The entry $`\langle \xi_i, \xi_j \rangle_D = \langle \xi, \xi' \rangle_D`$ does not depend on the basis, since the pairing is alternating, so each entry of $`M_c`$ may be defined with any $`(\xi, \xi', \alpha)`$. With a different basis the symbols $`N_p`$ change, and so do $`M_c`$ and the constants $`A, b_1, a_2, a_{q_1}, a_{q_2}`$, but Theorem B and its proof hold for each choice.

At $`q = q_k`$, $`L \otimes \mathbb Q_q = \mathbb Q_q \times \mathbb Q_{q^2}`$, with primes $`\mathfrak q_1`$ (degree 1) and $`\mathfrak q_2`$ (degree 2). A class $`\eta`$ of $`H^1(G_S, V)`$ has local components $`(a, b')`$ with $`a \equiv N(b')`$, and $`v_q(a)`$ is even. Its **class at $`q`$ is zero** if both are squares, that is, $`\eta`$ is a square in both completions.

**Local image at $`q`$.** For $`D = q u`$ with $`u`$ a unit at $`q`$, the Kummer image of $`E^{(D)}(\mathbb Q_q)/2`$ is a line $`\ell_q`$ spanned by $`\lambda = (a_0, b_0)`$, the class of the 2-torsion point $`T_1 = (D\theta_1, 0)`$: $`a_0 = f'(\theta_1)`$ and $`b_0 = D(\theta_1 - \theta_2)`$, which has odd valuation. $`\ell_q`$ is a ramified line (not the unramified one), and does not depend on the class of $`u`$, as units of $`\mathbb Q_q`$ are squares in $`\mathbb Q_{q^2}`$. Every Selmer class lies in $`\ell_q`$ at $`q`$. So $`P \to \ell_q`$ has a kernel of dimension at least 1, and for each plane $`P`$ the classes of $`P`$ that are zero at $`q_k`$ form a subspace $`K_k`$ of dimension 1 or 2.

## Proposition C

**Proposition C.** If $`\xi`$ or $`\xi'`$ has class zero at $`q`$, then $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$ for a prime $`\mathfrak Q`$ of $`F_\xi`$ over $`\mathfrak q_1`$. The primes over $`\mathfrak q_1`$ have one parity.

Proof. Parity: the valuations of $`\alpha`$ at the (one or two) primes over $`\mathfrak q_1`$ sum, over the prime of $`L`$, to $`v_{\mathfrak q_1}(N\alpha) \equiv v_{\mathfrak q_1}(\xi')`$, even.

Take representatives adapted to $`q`$ as in (e) of Step 8 of `inert-256.md`: $`s_1`$ in the coset fixed by $`G_q`$, $`s_2`$ in a swapped one, $`s_3 = \tilde\varphi s_2`$. For $`g \in G_q`$ the arguments $`s_j^{-1} g s_{g^{-1}(j)}`$ of $`y_\eta`$ lie in decomposition groups of $`L`$ at $`q`$. So a class with class zero at $`q`$ is $`0`$ on $`G_q`$ as a cochain. Let $`\eta \in \{\xi, \xi'\}`$ be the one with class zero.

- $`\eta = \xi`$: $`\xi|_{G_q} = 0`$, $`c^* = (1 + \omega)\xi`$ vanishes on $`G_q`$ and $`db|_{G_q} = \xi \cup \xi'|_{G_q} = 0`$.
- $`\eta = \xi'`$: $`\xi'|_{G_q} = 0`$, so $`c^* \cup \xi'|_{G_q} = 0`$ and $`db|_{G_q} = 0`$.

In both cases $`b_q = b|_{G_q}`$ is a character and $`M^*_q = \psi_K \cup b_q`$. $`\psi_K|_{G_q}`$ is the unramified nontrivial character, so $`a_q = b_q(t)`$ with $`t`$ a generator of tame inertia, and $`b_q(t) = \sum_{j=1}^3 b'_L(s_j^{-1} t s_j)`$, $`b'_L = b_L + y_1 y_2`$. A class $`\eta`$ of the Selmer group has a unit component at $`\mathfrak q_1`$, so $`y_\eta`$ is unramified there.

- $`j = 1`$: $`y_1(t_1) = y_2(t_1) = 0`$, $`b'_L(t_1) = b_L(t_1)`$, the Kummer character of $`\alpha`$ at a prime of $`F_\xi`$ over $`\mathfrak q_1`$, on inertia: $`[v_{\mathfrak Q}(\alpha) \text{ odd}]`$.
- $`j = 2, 3`$: on the decomposition group $`H_2`$ at $`\mathfrak q_2`$, $`y_\eta = 0`$ for one of the two, so $`y_1 y_2 = 0`$ as a function and $`db_L = y_2 \cup y_1 = 0`$: $`b'_L = b_L`$ is a character of $`H_2`$. $`s_3^{-1} t s_3 = s_2^{-1}\tilde\varphi^{-1} t \tilde\varphi s_2 = t_2^{q^{-1}} w`$ with $`w`$ wild, and $`q`$ is odd, so the two values are equal and cancel. $`\square`$

For $`\xi = \xi_E`$ in (256) this is Proposition 1 of `kappa_256`/Step 8 (e); the new case is $`\xi'`$ with class zero and $`\xi`$ not.

## Local formula at 2

If $`\xi`$ is a square in $`L_w`$, $`w \mid 2`$, then $`a_2 = [(-d, \alpha_{\mathfrak P})_{L_w} = -1]`$ for a prime $`\mathfrak P \mid 2`$ of $`F_\xi`$ (Step 8, local check, of `inert-256.md`; the proof uses only $`\xi|_{G_2} = 0`$, which needs the representatives in $`G_2`$).

## Case B2 (resolved)

Where $`\xi|_q = \xi'|_q = \lambda`$, $`b'_L(t_2^2) = (y_1 \cup y_2)(t_2, t_2) = 1`$ forces $`t`$ to have order 4 on $`\sqrt\alpha`$, $`b_L`$ is no character and the cancellation of $`j = 2, 3`$ fails. The local computation is finite: all cochains are inflated from a quotient of $`\Gamma = \langle \varphi, t \mid t^4, \varphi^8, \varphi t \varphi^{-1} = t^q \rangle`$ (`work/local_model.py`, `tame_check` in `inert_259_kappa.py`). It gives $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$, $`\tau = 1`$ exactly where $`F_\xi`$ is inert at $`\mathfrak q_1`$, for $`q \bmod 8 = 1, 3, 5, 7`$. Data (old run, original $`\alpha_{ij}`$): B2 with $`F`$ split at $`\mathfrak q_1`$: formula holds at 13 of 13; B2 inert: fails at 11 of 11 without $`\tau`$.

So no change of basis is needed and the $`\alpha_{ij}`$ of the page serve. Three base matrices per pair suffice.
