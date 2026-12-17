# Proofs: (39), (40) and (46) at split p

The statements are on [hexagonal.md](../docs/hexagonal.md). Each follows from three proved laws: (48) at split $`p`$ ([weights-p-adic.md](weights-p-adic.md), citing Hida–Tilouine and Betina–Hsieh), (29) ([twists-29.md](twists-29.md)) and (42) ([rvz-twists.md](rvz-twists.md)). Split means split in $`\mathbb Q(\sqrt{-3})`$, so $`p \equiv 1 \pmod 3`$. The derivations below are exact algebra and need no new computation.

| Law | Status | Gap |
|---|---|---|
| (39), all four lines | proved at $`p \equiv 1 \pmod 3`$, citing (48) at split $`p`$ | at $`p \equiv 2 \pmod 3`$, reduced to (48) at inert $`p`$ |
| (40), first line | proved at $`p \equiv 7 \pmod{12}`$ | at $`p \equiv 11 \pmod{12}`$, reduced to (48) at inert $`p`$ |
| (40), second line | no route found | the sign $`\varepsilon`$ of a square root |
| (46), first two lines squared | proved at $`p \equiv 1 \pmod{12}`$ | at $`p \equiv 5 \pmod{12}`$, reduced to (48) at inert $`p`$ |
| (46), the signs $`\Delta`$, and the third line | no route found | signs of square roots; the third line's $`\Lambda_3`$ was not reduced |

## Periods

$`E: y^2 = x^3 + 1`$ and $`\Omega = \Omega^+`$, its real period. By the setting of [twists-29.md](twists-29.md), $`\Omega^- = \Omega/\sqrt3`$. For a fundamental discriminant $`D`$, Birch's formula makes $`L(E^{(D)}, 1)\sqrt{\lvert D \rvert}/\Omega^{\mathrm{sign}\, D}`$ rational, and Manin–Drinfeld makes $`L(E^{(D)}, 1)/\Omega^+(E^{(D)})`$ rational. Where $`L(E^{(D)}, 1) \ne 0`$ this gives the periods of the twists up to rational factors:

| Twist | $`\Omega^+`$, up to $`\mathbb Q^\times`$ | Why nonzero |
|---|---|---|
| $`E^{(-4)}`$ | $`\Omega^-(E) = \Omega/\sqrt3`$ | $`L(E^{(-1)}, 1) \ne 0`$, $`r = 1`$ in twists-29.md |
| $`E^{(-8)}`$ | $`\Omega^-(E)/\sqrt8 \sim \Omega/\sqrt6`$ | $`r = 2`$ at $`n = 2`$ |
| $`E^{(8)}`$, its $`\Omega^-`$ | $`2\,\Omega^+(E^{(-8)}) \sim \Omega/\sqrt6`$ | PARI's $`\Omega^- = 2\,\Omega^+(E^{(-4)})`$ for one real component |

(48) is unchanged when $`\Omega`$ is multiplied by a rational $`c`$ prime to $`p`$: the left side changes by $`c^{-p}`$ and the right side by $`c^{-1}`$, and $`c^p \equiv c`$. So any rational multiple may be used. Its $`L`$-series have coefficients 0 at $`q \mid N`$; for these curves, with additive reduction at 2 and 3, that changes nothing on the right side, and on the left it is the $`L`$ of $`X_\chi`$, built from $`\psi`$ on ideals prime to 6. The Hecke character of $`E^{(D)}`$ is $`\psi \cdot (\chi_D \circ N)`$, so $`L(\psi^{2k-1} \otimes \chi, k)`$ is the $`L(\psi_{E^{(D)}}^{2k-1}, k)`$ of (48) with $`\chi = \chi_D`$.

## (39)

Let $`k = (p+1)/2`$ and $`V_{E, \Omega'}(k) = (k-1)!\, \pi^{k-1} L(\psi_E^{2k-1}, k)/\Omega'^{2k-1}`$. (48) at split $`p \nmid 6N`$ reads $`V_{E, \Omega_0}(k) \equiv \sqrt p\, L(E^{(p^*)}, 1)/\Omega_0 \pmod p`$, with $`\Omega_0 = \Omega^+`$ at $`p \equiv 1`$ and $`\Omega^-`$ at $`p \equiv 3 \pmod 4`$.

**$`X_1`$, $`p \equiv 1 \pmod 4`$.** $`X_1(p) = 3^{-t} V_{E, \Omega}(k)`$ with $`t = (p-1)/4`$. By (48) and the first line of (29) at $`d = p`$,

```math
X_1(p) \equiv 3^{-t}\, \frac{\sqrt p\, L(E^{(p)}, 1)}{\Omega} = 3^{-t}\, \frac{c_2\, \bigl(J(p) - 2K(p)\bigr)^2}{4\, \bigl(3 - (p/3)\bigr)} .
```

**$`X_{-4}`$, $`p \equiv 1 \pmod 4`$.** $`X_{-4}(p) = 3^{-t} V_{E^{(-4)}, \Omega/\sqrt3}(k)`$. By (48) for $`E^{(-4)}`$ and the second line of (29) at $`d = -p`$, written as $`\sqrt p\, L(E^{(-p)}, 1)/\Omega^- = (I - J)^2/(4(3 - (p/3)))`$:

```math
X_{-4}(p) \equiv 3^{-t}\, \frac{\sqrt p\, L(E^{(-p)}, 1)}{\Omega/\sqrt3} = 3^{-t}\, \frac{\bigl(I(p) - J(p)\bigr)^2}{4\, \bigl(3 - (p/3)\bigr)} .
```

**$`X_{-8}`$, $`p \equiv 1 \pmod 4`$.** $`X_{-8}(p) = 3^{-t} V_{E^{(-8)}, \Omega/\sqrt6}(k)`$. By (48) for $`E^{(-8)}`$ and (29) at $`d = -2p`$, $`\sqrt p\, L(E^{(-2p)}, 1)\sqrt6/\Omega = \sqrt{2p}\, L(E^{(-2p)}, 1)/\Omega^-`$, which is $`(I(2p) - J(2p))^2/(4(3 - (2p/3)))`$.

**$`X_8`$, $`p \equiv 3 \pmod 4`$.** Here $`k - 1`$ is odd. With $`\Omega_* = \Omega/\sqrt6`$, $`X_8(p) = 3^{-(k-1)/2}\, (k-1)!\, \pi^{k-1} L/(\sqrt3\, \Omega_*)^{2k-1} = 3^{-(3p-1)/4}\, V_{E^{(8)}, \Omega_*}(k)`$, and $`\Omega_*`$ is a rational multiple of $`\Omega^-(E^{(8)})`$. By (48) with $`p^* = -p`$ and (29) at $`d = -2p`$,

```math
X_8(p) \equiv 3^{-(3p-1)/4}\, \frac{\sqrt{2p}\, L(E^{(-2p)}, 1)}{\Omega^-} = 3^{-(3p-1)/4}\, \frac{\bigl(I(2p) - J(2p)\bigr)^2}{4\, \bigl(3 - (2p/3)\bigr)} ,
```

and $`3^{-(3p-1)/4} \equiv 3^{(p-3)/4}`$, as the exponents differ by $`p - 1`$. ∎

## (40), first line

$`p \equiv 3 \pmod 4`$, $`m = (p-3)/4`$, $`k = 2m + 2`$. The line of $`X_8`$ in (42) is $`X_8(2m+2) = u(m)^2/(6 \cdot 36^m)`$. With (39),

```math
\bigl(I(2p) - J(2p)\bigr)^2 \equiv \frac{4\, \bigl(3 - (2p/3)\bigr)}{3^m}\, \frac{u(m)^2}{6 \cdot 36^m} = 6\, \bigl(3 - (2p/3)\bigr) \Bigl(\frac34\Bigr)^m u(m)^2 \cdot 3^{-(4m+2)},
```

and $`3^{4m+2} = 3^{p-1} \equiv 1`$. ∎

## (46), first two lines squared

$`p \equiv 1 \pmod 4`$, $`m = t = (p-1)/4`$, $`k = 2m + 1`$. (42) gives $`X_{-4}(2m+1) = v(m)^2/(2 \cdot 4^m)`$ and $`X_{-8}(2m+1) = s(m)^2/4^m`$, and $`4^m = 2^{(p-1)/2} \equiv (2/p)`$. With (39):

- $`(I(p) - J(p))^2 \equiv 2\, (3 - (p/3))\, (2/p)\, 3^m\, v(m)^2`$. The note under (46) gives $`\Lambda_1^2 \equiv 2\, (3 - (p/3))\, (2/p)\, 3^m`$, so this is the square of the first line.
- $`(I(2p) - J(2p))^2 \equiv 4\, (3 + (p/3))\, (2/p)\, 3^m\, s(m)^2`$, as $`(2p/3) = -(p/3)`$. The square of the second line is $`\frac14 (3 + (p/3))^2 \Lambda_1^2 s^2 = \frac12 (3 + (p/3))^2 (3 - (p/3))\, (2/p)\, 3^m s^2`$, the same since $`(3 + (p/3))(3 - (p/3)) = 8`$. ∎

The signs, $`(2/p)\Delta(\mu)`$, $`(p/3)\Delta(\mu)`$ and the third line need the sign of a square root mod $`p`$. The squared laws do not see them, and no route was found.
