# Task 53 notes

- 20:30Z start. Read cubes.md, pairs.md, ramified.md, brandt.md, families.md cell, duodecic.py.
- Early identity (to verify): B(psi)*B(psibar) = T_psi*T_psi^5 = N(beta_psi) (from A*A' = beta1*beta5*Q^2, A=U1U7, A'=U5U11).
  So sign(B(psi))*sign(B(psibar)) is known from (202)/(212). Open: one sign.
- psi = psi3*psi4 (cubic x quartic); psi^7 = psi3*conj(psi4); psi^6 = Legendre symbol (quadratic twist).
- 20:31Z literature: downloaded ~/dl/t53 (Rosu 1711.03200, 2006.13097, Asai 0707.3711, Gurak). No source gives sign. Rosu 1711 Prop 4.14/Cor 4.16: cubic Gauss sum G^3=J=-p*pi gives cube root only up to omega^k (Kummer/Heath-Brown-Patterson).
  Davenport-Hasse: G(psi)G(psi*rho)=psibar(4)G(psi^2)G(rho), psi^7=psi*rho -> candidate source of sign bits (psi(4)=phi(2) sextic symbol of 2).
- Plan: data per prime: B_1 (a=1/7), B_5 (a=5/11), T=B_1*B_5?; arguments of U_h; bits.
- 20:50Z PROVED: B(psi)B(psi^5)=N(T_psi)=x^2-3y^2 (A*A'=(U1U11)(U5U7), cube + (194)); data 101/101 primes (p=1 mod 36 only nonzero), p<12000. work/dlib.py, gen_primes.py, rows.json.
  DATA: |B| prime factors all 2,3,+-1 mod 12 (norm from Z[sqrt3]); inert primes only squared. Hypothesis B=s*nat(|B|), nat=narrow sign (-1)^v2 * chi_-4(odd part); s=+-1 one sign per (p).
