# Theta values at CM points as square roots of L-values

For the congruent number curves y² = x³ − n²x, Guo, Ye and Yin write the central L-value as |θ|², for a theta sum θ at a CM point over Q(i). Rosu does the same for x³ + y³ = p over Q(ω). The laws below give θ itself, with its phase and sign, and add the twists of y² = x³ + 1. Each θ is a theta constant at i or √−3, times an integer, times a product of an elliptic function at torsion points whose square is the prime, up to a sign. The integer is Tunnell's count, or a square root of Ш. For x³ + y³ = p the square of the cubic Gauss sum takes the place of the product. Mod p the integer, sign included, is a Taylor coefficient of the same theta constant at the same CM point. For Tunnell's count that coefficient is Romik's sequence.

Laws (1), (2) and (8) are proved. Law (7) is proved at primes. Law (3) is proved up to sign at primes, and at primes (4) is equivalent to it. The rest are checked, each against a control that fails.

## 1. The laws

### Notation

- **Lemniscatic.** ϖ = Γ(1/4)²/(2√(2π)) = 2.62205…, and sl is Gauss's lemniscatic sine: sl′² = 1 − sl⁴, sl(ϖ/2) = 1.
  - θ₃(i) = Σ_k e^(−πk²) and θ₄(i) = Σ_k (−1)^k e^(−πk²), so θ₃(i)/2 = 2^(−3/4)·√(ϖ/π) and θ₄(i)/2 = √(ϖ/(4π)).
- **Congruent numbers.** n is odd and squarefree, with every prime ≡ 1 (mod 4).
  - b is even with b² ≡ −1 (mod n²), and τ_n = (b + i)/(2n²).
  - π_n is the divisor of b − i of norm n that is primary, ≡ 1 (mod 2 + 2i).
  - θ(τ) = Σ_k (k/n)·e^(2πik²τ) and θ₀(τ) = Σ_k e^(2πik²τ), over all integers k.
  - (z/π_n)₄ is the quartic residue symbol, multiplied over the primes of π_n.
  - A, B, C, D count the solutions of n = 2x² + y² + 8z², 2x² + y² + 32z², 4x² + y² + 8z² and 4x² + y² + 32z². By Tunnell, L(E_n, 1) is a constant times (A − 2B)²/√n for E_n: y² = x³ − n²x, and L(E_2n, 1) is a constant times (C − 2D)²/√n.
  - G₄(π_n) = Σ_{r mod n} (r/π_n)₄·e^(2πir/n).
  - β_p ≡ ((p − 1)/2)! (mod π_p) is ±i, and β_n = ∏ β_p·∏_{p<q} (p/q) over the primes of n.
- **Hexagonal.** ω = e^(2πi/3), and f = −2℘/℘′ for the lattice Z + Zω. κ' is the constant with κ'⁶ = −i·3^(9/2)·Γ(1/3)¹⁸/(2¹²·π⁶).
  - θ₃(√−3) = Σ_k e^(−π√3k²) and θ₄(√−3) = Σ_k (−1)^k e^(−π√3k²).
  - p ≡ 1 (mod 12) is prime, b is odd with b² ≡ −3 (mod 4p²), and τ = (b + √−3)/(2p²).
  - q ≡ 1 (mod 3) is the prime of Z[ω] of norm p with q² | (b − √−3)/2. q* is its associate ≡ 1 (mod 2√−3).
  - Q_q = ∏_{k=1}^{(p−1)/2} κ'·f(k/q).
  - E^(p): y² = x³ + p³ and E^(−2p): y² = x³ − 8p³. c₂ is the Tamagawa number at 2 of E^(p), 3 when p ≡ 1 (mod 8) and 1 otherwise. Ш is the analytic order of the Tate–Shafarevich group of the curve at hand.
  - (−12/p)₄ = (−12)^((p−1)/4) mod p, which is ±1. (2/q)₃ ≡ 2^((p−1)/3) (mod q) is the cubic residue symbol.
  - (2/𝔓)₁₂ ≡ 2^((p−1)/12) at the prime 𝔓 of Z[ζ₁₂] over q on which ζ₁₂ ≡ −β·ω, with β ≡ ((p − 1)/2)! (mod p).
- **Taylor coefficients.** D = (1/2πi)·d/dτ. On weight k, ∂f = Df − k·f/(4π·Im τ) is the non-holomorphic derivative, and ∂^m is m steps of it with the weight rising by 2 each step.
  - With m = (p − 1)/4 and z₀ = i or √−3, T_f = ∂^m f(z₀)/(f(z₀)·θ₃(z₀)^(4m)). For θ₃ and θ₄, of weight ½, this is a polynomial in θ₂⁴/θ₃⁴ and E₂*/θ₃⁴ at z₀ with rational coefficients (Zagier's recursion). At i those values are ½ and 0; at √−3 they are ½ − √3/4 and √3/4.
  - The integers d(n) = 2^(7n)·T_θ₃(i) at m = 2n, e(m) = 16^m·T_θ₄(i), s(m) = (32√3)^m·T_θ₃(√−3) and w(k) = (16√3)^(3k)·T_θ₄(√−3) at m = 3k.
  - The first terms: d = 1, 1, −1, 51, 849, −26199, … (Romik's sequence, OEIS A317651); e = 1, −1, −1, −3, 17, −9, 111, …; s = 1, −1, 9, 39, 753, −5265, …; w = 1, −12, 1728, 767232, ….

### The congruent number curves

```text
(1)  P_n = ∏_{a=1}^{(n−1)/2} sl(aϖ/π_n),   P_n² = π_n

(2)  θ₀(τ_n) = π_n · θ₃(i)

(3)  θ(τ_n)     = −(i/π_n)₄  · (θ₃(i)/2) · (A − 2B) · P_n
     θ(τ_n + ½) = −(−2/π_n)₄ · (θ₄(i)/2) · (C − 2D) · P_n

(4)  θ(τ_n)·n^(1/4)     = −β_n ·            (θ₃(i)/2) · (A − 2B) · G₄(π_n)
     θ(τ_n + ½)·n^(1/4) = −β_n · (2i/π_n)₄ · (θ₄(i)/2) · (C − 2D) · G₄(π_n)

(5)  A − 2B ≡ −2·(−2)^((p−1)/8)·d((p−1)/8)   (mod p),   p ≡ 1 (mod 8)

(6)  C − 2D ≡ −2·2^(−(p−1)/4)·e((p−1)/4)    (mod p),   p ≡ 1 (mod 4)
```

In terms of T, (5) reads A − 2B ≡ −2·(−1)^((p−1)/8)·T_θ₃(i) and (6) reads C − 2D ≡ −2·2^(−(p−1)/4)·T_θ₄(i). As |A − 2B| and |C − 2D| stay far below p/2, each congruence fixes the integer with its sign. At p = 17, d(2) = −1 and −2·(−2)²·(−1) = 8 = A − 2B.

### The twists of y² = x³ + 1

```text
(7)  Q_n = ∏_{k=1}^{(n−1)/2} κ'·f(k/π_n),   Q_n² = (−√−3/π_n)₂ · π_n

(8)  θ₀(τ) = q*·θ₄(√−3),   θ₀(τ + ½) = (−2/p)·q*·θ₃(√−3)

(9)  L(E^(p), 1) = π·|θ(τ)|²/(√(9 + 6√3)·p)
     θ(τ)² = (−12/p)₄ · 12·c₂·Ш · θ₄(√−3) · θ₀(τ)
     θ(τ)  = 2√3·θ₄(√−3) · (2/𝔓)₁₂ · M_p · Q_q,   M_p² = c₂·Ш

(10) L(E^(−2p), 1) = π·|θ(τ + ½)|²/(12^(1/4)·p)
     θ(τ + ½)² = (−12/p)₄ · 4·Ш · θ₃(√−3) · θ₀(τ + ½)
     θ(τ + ½)  = 2·θ₃(√−3) · (2/q)₃ · M'_p · Q_q,   M'_p² = Ш

(11) 6·M_p/√3 ≡ (−3)^((p−1)/8)·w((p−1)/12)   (mod p),   p ≡ 1 (mod 24)
     2i·M_p   ≡ (−3)^((p−5)/8)·w((p−1)/12)   (mod p),   p ≡ 13 (mod 24),   i ≡ ((p − 1)/2)!

(12) 2·M'_p ≡ (2/p)·(−(2ω + 1))^((p−1)/4)·s((p−1)/4)   (mod q)
```

In (7), n is squarefree with every prime ≡ 1 (mod 3), and π_n ≡ 1 (mod 3) is a product of one prime of Z[ω] over each. At a prime p, π_p = −(a + bω) with a ≡ 2 and b ≡ 0 (mod 3), and (−√−3/π_n)₂ is the Jacobi symbol of −√−3 = −1 − 2ω. In (9) and (10), M_p/√c₂ and M'_p are integers, the counterparts of A − 2B and C − 2D. In T, (11) and (12) read 2√3·M_p ≡ (3/i)^((p−1)/4)·T_θ₄(√−3) and 2·M'_p ≡ (3/(2i))^((p−1)/4)·T_θ₃(√−3). The first holds at either √3 mod p; the second needs √3 ≡ −i·(2ω + 1) (mod q), which is where M'_p depends on b.

### Sums of two cubes

Take p ≡ 1 (mod 9) prime and π₁ = −(a + bω) the primary prime of norm p, with a ≡ 2 and b ≡ 0 (mod 3). Let R_p = Σ_r (r/π̄₁)₃·θ_r/θ_0 be Rosu's sum of theta quotients at a CM point, whose |R_p|² gives L(1) of x³ + y³ = p, and g = Σ_k (k/π̄₁)₃·e^(2πik/p) the cubic Gauss sum. B_k are the integers of Rodriguez Villegas and Zagier (OEIS A206309: B₁ = −2, B₂ = −152).

```text
(13) S_p = |R_p|²/(27·p^(2/3)) is a square, and 0 when p = n³ − (n − 1)³

(14) R_p·p^(2/3)/g² = 3√−3·ω^((a+1)/3)·t_p,   t_p an integer,   t_p² = S_p

(15) t_p ≡ (2ω + 1)^((p−10)/3)·((p − 1)/3)!·B_((p−1)/9)   (mod π̄₁),   ω read mod π̄₁
```

In (14), g² takes the place of Rosu's cube root π^(2/3), and ω^((a+1)/3), set by π₁ mod 9, takes that of her chosen cube root of unity. As S_p < p/2, (15) fixes t_p with its sign.

### Status and checks

Each law has a script in `laws/` that checks it against a control, a nearby variant that must fail. `./run.sh` reruns every script and writes `results/`; it needs only [uv](https://docs.astral.sh/uv/). The scripts, the derivations and this text were written by Claude (Anthropic), running as an agent on the author's machine. No expert has reviewed them.

| Law | Status | Holds at | Control, and where it holds |
|---|---|---|---|
| (1) | proved | all 211 primes p ≡ 1 (mod 4) below 3,000 and all 172 pairs (n, b) at composite n below 1,300 | π̄_n for π_n: none |
| (2) | proved | the same 211 and 172 | π̄_n for π_n: none |
| (3) | at primes, proved up to sign; the vanishing proved at n ≡ 5 (mod 8) | odd: all 85 primes and 36 pairs with A ≠ 2B, and θ = 0 at all 126 and 136 others; even: all 184 primes and 160 pairs with C ≠ 2D | √π_n, no symbol: 44 of 85 and 24 of 36; even without the symbol: 39 of 184 |
| (4) | at primes, equivalent to (3) | odd: all 85 primes and 36 pairs; even: all 184 and 160 | at composite n without ∏ (q/q′): 16 of 36 |
| (5) | checked | all 155 primes p ≡ 1 (mod 8) below 6,000 with A ≠ 2B; p divides the right side at all 31 with A = 2B; θ(τ_p) meets it through (4) at all 85 below 3,000 | without (−2)^((p−1)/8): 35 of 155 |
| (6) | checked | all 340 primes p ≡ 1 (mod 4) from 13 to 6,000 with C ≠ 2D, and all 42 with C = 2D; θ(τ_p + ½) at all 183 below 3,000 | (2/p) for 2^(−(p−1)/4): 69 of 340 |
| (7) | proved at primes | all 384 primes p ≡ 1 (mod 3) below 6,000 and all 319 products of two or three such primes below 200 | Q_n² = π_n: 186 of 384 and 155 of 319 |
| (8) | proved | all 198 pairs (p, b) below 3,000; the multiplier at all 1,150 q* = s + tω with \|s\|, \|t\| ≤ 61 | q̄* for q*: none |
| (9) | checked | the L-value at all 198 pairs; the square and the root at all 164 with θ ≠ 0 | without (−12/p)₄: 74 of 164; without (2/𝔓)₁₂ the quotient is real at 22 |
| (10) | checked | the L-value at all 198 pairs; the square and the root at all 172 with θ ≠ 0 | without (−12/p)₄: 66 of 172 |
| (11) | checked | all 82 primes below 3,000 with M_p ≠ 0; p divides the right side at all 17 with M_p = 0 | without the power of −3: 7 of 82 |
| (12) | checked | all 172 pairs with M'_p ≠ 0, and all 26 with M'_p = 0 | ω read mod q̄: 80 of 172 |
| (13) | checked | all 127 primes p ≡ 1 (mod 9) below 6,000; S_p = 0 at all 15 of the form n³ − (n − 1)³ | (r/π₁)₃ for (r/π̄₁)₃: a square at 12 |
| (14) | checked | all 78 with S_p ≠ 0 | without ω^((a+1)/3): 25 of 78 |
| (15) | proved up to sign (Rodriguez Villegas and Zagier); the sign checked | all 78 with S_p ≠ 0; p divides the right side at all 49 with S_p = 0 | ω read mod π₁: none |

| Script | Laws | Output |
|---|---|---|
| [laws/lemniscatic.py](laws/lemniscatic.py) | (1)–(4) | [results/lemniscatic.txt](results/lemniscatic.txt) |
| [laws/lemniscatic_sign.py](laws/lemniscatic_sign.py) | (5), (6) | [results/lemniscatic_sign.txt](results/lemniscatic_sign.txt) |
| [laws/hexagonal.py](laws/hexagonal.py) | (7)–(10), with PARI | [results/hexagonal.txt](results/hexagonal.txt) |
| [laws/hexagonal_sign.py](laws/hexagonal_sign.py) | (11), (12) | [results/hexagonal_sign.txt](results/hexagonal_sign.txt) |
| [laws/cubic.py](laws/cubic.py) | (13)–(15) | [results/cubic.txt](results/cubic.txt) |

The shared code is in [laws/common.py](laws/common.py), [laws/square.py](laws/square.py) (Z[i]), [laws/hexagon.py](laws/hexagon.py) (Z[ω]) and [laws/taylor.py](laws/taylor.py), which computes T_f mod p in O(p²) steps and exactly over Q(√3).

## 2. Proofs

### (1) P_n² = π_n

Eisenstein's division formula, from his proof of quartic reciprocity, gives sl(π_n z) = sl(z)·F(sl(z)⁴)/G(sl(z)⁴) for primary π_n. Here F is monic of degree (n − 1)/4 with F(0) = π_n. The zeros of F are the sl(aϖ/π_n)⁴, with a over a quarter system of the nonzero residues mod π_n. So

```text
∏_a (−sl(aϖ/π_n)⁴) = π_n.
```

Take every a ≡ 0 (mod 1 + i). As Z/n ≅ Z[i]/π_n, each k = 1, …, n − 1 is k = u·a + λ·π_n for one unit u, one a and some λ ∈ Z[i], and λ ≡ k (mod 1 + i) since π_n ≡ 1. Two facts finish it:

- sl(iz) = i·sl(z), so ∏_u sl(uz) = −sl(z)⁴;
- sl(z + λϖ) = (−1)^(Re λ + Im λ)·sl(z).

Hence ∏_{k=1}^{n−1} sl(kϖ/π_n) = (−1)^(1 + 2 + ⋯ + (n−1))·∏_a (−sl(aϖ/π_n)⁴) = π_n, the sign being +1 as n ≡ 1 (mod 4). Last, n − k = π_n·π̄_n − k with π̄_n ≡ 1 (mod 1 + i), so sl((n − k)ϖ/π_n) = −sl(−kϖ/π_n) = sl(kϖ/π_n). Pairing k with n − k turns the product over k into P_n². ∎

### (2) θ₀(τ_n) = π_n·θ₃(i)

Write π_n = x + yi, with x odd and x + y ≡ 1 (mod 4), and s = sign(x² − y²). Since π_n² divides b − i, ν = (b + i)/π̄_n² is a Gaussian integer, and π_n² ≡ 1 (mod 4) gives ν ≡ i (mod 2). The matrix

```text
γ = s·[[Im ν, Re ν/2], [2·Im π_n², Re π_n²]]
```

then lies in Γ0(4): c = 4sxy, d = |x² − y²|, and the determinant is Im(ν·π̄_n²) = Im(b + i) = 1. It maps i/2 to ν/(2π_n²) = τ_n, with cτ + d = s·π_n² at τ = i/2. As θ₀(i/2) = θ₃(i), θ₀(τ_n) = j(γ)·θ₃(i), with Shimura's multiplier j(γ) = (c/d)·ε_d⁻¹·√(s·π_n²).

There are two cases, by Jacobi reciprocity and the supplement for 2:

- |x| > |y|: d ≡ 1 (mod 4), ε_d = 1 and (c/d) = sign x. The principal √(π_n²) is sign(x)·π_n.
- |x| < |y|: d ≡ 3 (mod 4), ε_d = i and (c/d) = −sign y. The principal √(−π_n²) is −sign(y)·i·π_n.

Either way j(γ) = π_n. ∎

### The vanishing in (3) at n ≡ 5 (mod 8)

Split k by its class r mod n: θ(τ_n) = Σ_r (r/n)·x_r, with x_r = Σ_{k ≡ r} e^(πik²(b+i)/n²). Jacobi's transformation at τ = i, with n² | b² + 1 and b even, gives x_{br} = x_r. Also (b/p) = (−1)^((p−1)/4) for each p | n, so (b/n) = −1 exactly when n ≡ 5 (mod 8). There the sum equals minus itself, and θ(τ_n) = 0. ∎

This is the vanishing of L(E_n, 1) at root number −1, seen without L-functions.

### The phase in (3), and (3) up to sign at primes

θ has real coefficients, so the conjugate of θ(τ_b) is θ(τ_{−b}). Poisson summation gives θ(τ) = n^(−1/2)·(−2iτ)^(−1/2)·θ(−1/(4n²τ)), and −1/(4n²τ_b) = γ(τ_{−b}) with

```text
γ = [[(X + bY)/m, Y/2], [−2n²Y, X − bY]] ∈ Γ0(4n²).
```

Here m = (b² + 1)/n², and X + iY, with Y even, is a unit u times the conjugate of ν, a Gaussian integer of norm m. On Γ0(4n²), θ and θ₀ have the same multiplier up to the factor (d/n). The Fricke relation for θ₀ ties θ₀(n²τ) to θ₀(−1/(4n²τ)), and n²τ_b = (b + i)/2. So

```text
θ(τ_b)/θ̄(τ_b) = √n·(d/n)·θ₀(i/2)/θ₀(τ_{−b}).
```

By (2), θ₀(τ_{−b}) = π̄_n·θ₃(i). Next, d ≡ X − iY = ū·ν (mod π_n) with ν ≡ 2i/π̄_n², and π_n primary forces u = ±i. So (d/n) is −1 to the number of primes of n that are ≡ 5 (mod 8), and for n ≡ 1 (mod 8)

```text
θ(τ_n)² = (π_n/√n)·|θ(τ_n)|².
```

At a prime p ≡ 1 (mod 8), Guo, Ye and Yin's L(E_p, 1) = π·|θ(τ_p)|²/(4√2·p) with Tunnell's formula gives |θ(τ_p)| = (θ₃(i)/2)·|A − 2B|·p^(1/4). (This was checked against PARI's L-values at all 21 primes p ≡ 1 (mod 4) below 200.) With (1),

```text
θ(τ_p)² = π_p·(θ₃(i)/2)²·(A − 2B)² = ((θ₃(i)/2)·(A − 2B)·P_p)²,
```

which is the odd law of (3) squared. At p ≡ 5 (mod 8) both sides of (3) vanish. So at primes the odd law holds up to sign. ∎

### (3) and (4) are equivalent at primes

Matthews proved G₄(π) = −β·(2i/π)₄·ζ₈^((p−1)/2)·p^(1/4)·∏_{r=1}^{(p−1)/2} sl((1 − i)rϖ/π). His product is ((1 − i)/π)₂·(2/p)·P_p by Gauss's lemma: for each r, (1 − i)r ≡ c_r (mod π) with |c_r| < p/2, the |c_r| run over 1, …, (p − 1)/2, and the shift rule for sl gives a factor (−1)^(c_r)·sign c_r. So

```text
G₄(π)/p^(1/4) = −β·(2i/π)₄·ζ₈^((p−1)/2)·((1 − i)/π)₂·(2/p)·P_p.
```

Put this into (4) and use β² = −1. The odd law of (4) becomes the odd law of (3) exactly when

```text
(i/π)₄ = (2i/π)₄·ζ₈^((p−1)/2)·((1 − i)/π)₂·(2/p).
```

From 2i = −(1 − i)², (2i/π)₄ = (−1)^((p−1)/4)·((1 − i)/π)₂, and ζ₈^((p−1)/2) = i^((p−1)/4) = (i/π)₄. So the right side is (−1)^((p−1)/4)·(2/p)·(i/π)₄, and (−1)^((p−1)/4)·(2/p) = 1 at every p ≡ 1 (mod 4). For the even law the condition is (−2/π)₄ = (2i/π)₂·ζ₈^((p−1)/2)·((1 − i)/π)₂·(2/p), with (2i/π)₂ = (2/p)·(−1)^((p−1)/4). From −2 = i³·(1 − i)², both sides are (−1)^((p−1)/4)·i^((p−1)/4)·((1 − i)/π)₂. ∎

So at primes (4) carries the same open sign as (3), with no transcendental product left.

### (7) at primes

The proof follows the appendix of Matthews's quartic paper. Put X = ℘/λ² and Y = ℘′/λ³ with λ⁶ = g₃(Z + Zω), so that (X, Y) lies on E₃: Y² = 4X³ − 1 and κ'·f = (κ'/λ)·(−2X/Y). Take ϖ₁ = −π₁ ≡ 1 (mod 3) and the torsion point f₁ = ρ/ϖ₁, with ρ a generator of the period lattice of E₃. Eisenstein's product ∏_{r=1}^{p−1} X(rf₁) = ϖ₁⁻² (Matthews I, (3.6)) reduces the law to

```text
∏_{r=1}^{p−1} Y(rf₁) = (−1)^((p−1)/6)·(√−3/ϖ₁)₂·(√−3)^(3(p−1)/2)·ϖ₁⁻³.
```

Matthews proves the lemniscatic case (II, pp. 48–50) and remarks that the method works for any curve with complex multiplication. On E₃ his steps go through:

- The product of Y over a coset of the 2-torsion has no zeros or poles, so it is constant. It is −27, from 4e³ = 1 at the 2-torsion.
- Y(ϖ₁u) = c·∏_r Y(u + rf₁) gives ϖ₁⁻³ = c·∏ Y(rf₁). With the constant above, c⁴ = 27^(−(p−1)), so c = (√−3)^(−3(p−1)/2)·η with η⁴ = 1.
- Lubin–Tate theory gives ∏ Y(rf₁) = ϖ₀⁻³ up to a factor ≡ 1 at the prime over ϖ₁, where ϖ₀ = (−1)^((p−1)/6)·ϖ₁ is the Frobenius of y² = x³ − 16 ≅ E₃.
- Euler's criterion, (√−3)^((p−1)/2) ≡ (√−3/ϖ₁)₂ (mod ϖ₁), forces η = (−1)^((p−1)/6)·(√−3/ϖ₁)₂, since distinct fourth roots of unity stay distinct mod ϖ₁.

Last, κ'⁶/λ⁶ = −(√−3)⁹/2⁶ turns the X and Y products into Q_p² = (−√−3/π₁)₂·π₁. ∎

The symbol is the square root of the discriminant, read mod ϖ₁.

### (8)

Write q* = s + tω, with s odd, t even and s + t ≡ 1 (mod 3), and τ₀ = (1 + √−3)/2, where θ₀(τ₀) = θ₄(√−3).

- ν = (b + √−3)/(2q̄*²) lies in Z[ω] = Z + Zτ₀, since q̄*² divides (b + √−3)/2. Write ν = ατ₀ + β and q*² = cτ₀ + d. Then αd − βc = Im(ν·q̄*²)/Im τ₀ = 1, and γ = [[α, β], [c, d]] maps τ₀ to ν/q*² = τ.
- c = t(2s − t) ≡ 0 (mod 4) and d = s(s − 2t) ≡ 1 (mod 4), so γ ∈ Γ0(4) and ε_d = 1.
- 2s − t ≡ −t (mod s), 2s − t ≡ 3t (mod s − 2t) and s − 2t ≡ 1 (mod 3), so Jacobi reciprocity gives (c/|d|) = (−1/|d|)·sign(s − 2t) = sign(s).
- With r = t/s, Shimura's sign for c < 0 and d < 0 applies exactly when r > 2, and the principal √(q*²) is sign(2s − t)·q*. As sign(s)·sign(2s − t) = sign(2 − r), the multiplier (c/d)·ε_d⁻¹·√(cτ₀ + d) is q* in every case.

For τ + ½, write q* = a + t₁√−3 and z₁ = √−3/2, where θ₀(z₁) = θ₃(√−3). The matrix γ' = [[α + c/2, (α + d)/2 + c/4 + β], [c, d + c/2]] lies in Γ0(4) and maps z₁ to τ + ½, with cz₁ + d' = q*², c = 4at₁ and d' = a² − 3t₁² ≡ 1 (mod 4). Reciprocity gives (c/d') = sign(a)·(−2/p), whether t₁ or a is even: the power of 2 in c, with the class of the odd part of a mod 3, supplies (−2/p). As √(q*²) = sign(a)·q*, the multiplier is (−2/p)·q*. ∎

### The checked laws

- (5), (6), (11) and (12) are checked only. Section 3 gives the route to a proof.
- (9) and (10) are checked only. The modulus laws match PARI's L-values to 1e−9 at every pair.
- (13) and (14) are checked only. Rosu proves that S_p gives L(1) of x³ + y³ = p, up to the period and the Tamagawa numbers.
- (15) holds up to sign by Rodriguez Villegas and Zagier, who prove √S_p ≡ ±(√−3)^((p−10)/3)·((p−1)/3)!·B_((p−1)/9) (mod p) and S_p < p/2. The + sign for t_p is checked.

## 3. Open questions

- **The sign in (3) and (4).** At primes the open part of (3) is the single congruence (5), read on the theta side: θ(τ_p)·p^(1/4)/(−β·(θ₃(i)/2)·G₄(π)) ≡ −2·(−1)^((p−1)/8)·T_θ₃(i) (mod p). Half of a proof is plain. Since (k/p) ≡ (k²)^((p−1)/4) (mod p), the twisted theta is the (p − 1)/4-th power of D applied to θ₀, coefficient by coefficient, mod p. What remains is p-adic: passing from D^m at τ_p to ∂^m at i, through Katz's p-adic modular forms at an ordinary CM point. Rodriguez Villegas and Zagier took this route for x³ + y³ = p.
- **The same for (6), (11) and (12)**, with base points θ₄(i), θ₄(√−3) and θ₃(√−3).
- **Composite n in (5) and (6).** Mod a prime q | n, the twisted theta is D^m applied to a theta twisted by the character of n/q. Its Taylor coefficients belong to a theta of level (n/q)², and no congruence is known yet.
- **(9) and (10).** The Fricke route that proves the phase in (3) fails here. The Fricke involution takes τ, of discriminant −3, to a point of discriminant −48, where no matrix of Γ0(4p²) leads back.
- **The even law of (3)**, θ(τ_n + ½), has no proof of its phase.
- **(7) at composite n.** The product does not split as the lemniscatic one does. Q_n = ±Q_p·Q_q at every n = pq tried, and no product of sextic residue symbols gives the sign.
- **A classical rule for the sign of M_p.** None was found among Legendre symbols of factorials, cubic and quartic characters of 2 and 3, 1,594 ternary forms with 3-smooth coefficients, or the weight 3/2 cusp forms of levels 36 to 576. (11) gives the sign mod p.
- **Q(√−7).** Rodriguez Villegas and Zagier give integers B(1, p) for twists of a Hecke character of Q(√−7), and could not match them with a weight 3/2 form (1993, §8). A Taylor congruence at (1 + √−7)/2 may give them.
- **Mod p².** Whether (5), (6), (11), (12) and (15) lift.

## 4. Sources

- Guo, Ye and Yin, [arXiv:2505.13133](https://arxiv.org/abs/2505.13133), Theorems 1.1 and 6.3: the moduli |θ(τ_p)| and |θ(τ_p + ½)|.
- J. B. Tunnell, [A classical Diophantine problem and modular forms of weight 3/2](https://geodesic.mathdoc.fr/item/IM_1983__72_143024), Invent. Math. 72 (1983) 323–334.
- C. R. Matthews, [Gauss sums and elliptic functions I: The Kummer sum](https://geodesic.mathdoc.fr/item/IM_1979__52_142647), Invent. Math. 52 (1979) 163–185, and [II: The quartic sum](https://geodesic.mathdoc.fr/item/IM_1979__54_142671), Invent. Math. 54 (1979) 23–52; Eisenstein's products, the quartic Gauss sum (p. 51), the cubic one (Theorem 1), and the appendix method (pp. 48–50).
- T. Asai, [Elliptic Gauss sums and Hecke L-values at s = 1](https://arxiv.org/abs/0707.3711), (II.26), for Matthews's quartic formula in this normalization.
- G. Shimura, On modular forms of half integral weight, Ann. of Math. 97 (1973) 440–481, [doi:10.2307/1970831](https://doi.org/10.2307/1970831): the multiplier (c/d)·ε_d⁻¹·√(cz + d).
- D. Zagier, [The 1-2-3 of modular forms](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf), §5.2, (64)–(66): the recursion for ∂^m.
- D. Romik, [The Taylor coefficients of the Jacobi theta constant θ₃](https://arxiv.org/abs/1807.06130), and [OEIS A317651](https://oeis.org/A317651).
- Work on d(n) mod p, none of which ties it to Tunnell's counts: Scherer, [arXiv:1904.04509](https://arxiv.org/abs/1904.04509); Guerzhoy, Mertens and Rolen, [arXiv:1904.09040](https://arxiv.org/abs/1904.09040); Krattenthaler and Müller, [arXiv:2304.11471](https://arxiv.org/abs/2304.11471).
- A. Rosu, [arXiv:1711.03200](https://arxiv.org/abs/1711.03200): R_p and S_p for x³ + y³ = p.
- F. Rodriguez Villegas and D. Zagier, [Which primes are sums of two cubes?](https://people.mpim-bonn.mpg.de/zagier/files/mpim/95-61/fulltext.pdf), §1 and §3–4, and [OEIS A206309](https://oeis.org/A206309).
- F. Rodriguez Villegas and D. Zagier, [Square roots of central values of Hecke L-series](https://people.mpim-bonn.mpg.de/zagier/files/mpim/92-68/fulltext.pdf), §8.
- N. M. Katz, [p-adic interpolation of real analytic Eisenstein series](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf), Ann. of Math. 104 (1976) 459–571.
