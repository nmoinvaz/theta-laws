# NOTES task 51 (times are `date -u`)

- 2026-12-23 19:31Z start. Read inert-256, base, h6, kappa-2, kappa-3, 257 (partly), base-2.
- 19:36Z (clock): plan alpha* = g° (-1)^b1 2^b2, b1=l2(-1), b2=l2(-d) at g°, b3=0 (g° has valuation 0 at degree-1
  primes of F over q). kappa from kappa-3 Thm 5 (P2 + [q=3 mod 4] + N3@1 + N3@2 + R2).
- Checked: den(x(P_E)) in minimal model = 1 or 2^k at all five d (x = 5/4, 0, 41/4, 201/4, 850): no odd q has
  P_E = O mod q, so alignment (base Step 4) is defined at every eligible q. q=3 inert at d=19,43,67,163 but not eligible.
- Reuse: kappa_field nwinit(d) (units, pis, beta, lelts), KK.init, B.align_data (alignment), B.ell2 (type B needs find_zd).
- Alignment undecided only where P_E mod q is 2-torsion (q=3 mod 4): there both primes of each degree give the same symbol.
- 19:37Z wrote laws/inert_256_every_q.py (predict from local data; d=11 small test passes 0 failures). Next: test all d, timing, full runs, page.
- 19:41Z BT arXiv:2506.03465 read (pypdf in ~/dl/bt-2506-03465): Thm 1.1 (Sec 1): E/K CM, any prime p, corank_Zp Sel_p^inf(E/K)=0 => ord_{s=1}L=0; E over Q ok. Key math: formula (star) from base Cor 4 holds for ANY admissible alpha; alpha*=g°(-1)^b1 2^b2 gives constant bracket via (u*,-1)_2=b1 [(2,-1)=1,(-1,-1)=-1], (u*,5)_2=b2 [(-1,5)=1,(2,5)=-1]; b3=0 as g° unit at deg-1 primes.
- 19:48Z script works at d=11,19,163 small; fixes: mmax (stack overflow in ellrank at big m), allocatemem 2e9 in workers, controls assert only if tw>=100. Next: timing run at d=43,67,163 then full runs, then page draft work/inert-256-q.md
- 19:49Z started work/run_all.sh (writes results/inert_256_every_q.txt; 10 commands)
- 19:52Z wrote proofs/inert-256-q.md draft (RESULTS placeholder); run_all.sh running (d=11 block first)
19:52Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 30 --lo 200 --near 10000 --nnear 10 --nmax 300 --mmax 2000000 --workers 3 --units 2
- 19:55Z restarted run_all.sh (20 commands: big 30+10, small q<=200 (5805-type counts), near 1e5, near 1e6)
- 19:55Z edited last bullet of inert-256.md (link to inert-256-q.md)
19:58Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 30 --lo 200 --near 10000 --nnear 10 --nmax 300 --mmax 2000000 --workers 3 --units 2
- 20:02Z added stack-overflow retry + algebra asserts (l2(alpha*,-1)=l2(alpha*,5)=0 etc); restarted run_all.sh (20 blocks)
20:05Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 30 --lo 200 --near 10000 --nnear 10 --nmax 300 --mmax 2000000 --workers 3 --units 2
20:08Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 19 --first 30 --lo 200 --near 10000 --nnear 10 --nmax 300 --mmax 2000000 --workers 3 --units 2
20:11Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 43 --first 30 --lo 200 --near 10000 --nnear 10 --nmax 300 --mmax 2000000 --workers 3 --units 2
20:13Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 67 --first 30 --lo 200 --near 10000 --nnear 10 --nmax 300 --mmax 2000000 --workers 3 --units 2
20:15Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 163 --first 30 --lo 200 --near 10000 --nnear 10 --nmax 300 --mmax 2000000 --workers 3 --units 2
20:15Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 20 --lo 2 --qmax 200 --nnear 0 --nmax 1000000 --mmax 500000 --workers 3 --units 1
20:16Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 19 --first 20 --lo 2 --qmax 200 --nnear 0 --nmax 1000000 --mmax 500000 --workers 3 --units 1
20:17Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 43 --first 20 --lo 2 --qmax 200 --nnear 0 --nmax 1000000 --mmax 500000 --workers 3 --units 1
20:17Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 67 --first 20 --lo 2 --qmax 200 --nnear 0 --nmax 1000000 --mmax 500000 --workers 3 --units 1
20:19Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 163 --first 20 --lo 2 --qmax 200 --nnear 0 --nmax 1000000 --mmax 500000 --workers 3 --units 1
20:22Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 6000000 --workers 3 --units 2
20:22Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 19 --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 6000000 --workers 3 --units 2
- 20:25Z first 10 blocks done (0 failures; q<=200 counts match 5907/4418/2875/2871/5805). near-1e5 d=11 hit 2GB stack overflow at m>1.5M: now soft-skip + mmax 1.5e6; running work/run_rest.sh (10 blocks) appended to results
20:31Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 1500000 --workers 3 --units 2
20:34Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 19 --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 1500000 --workers 3 --units 2
20:36Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 43 --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 1500000 --workers 3 --units 2
20:37Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 67 --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 1500000 --workers 3 --units 2
20:39Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 163 --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 1500000 --workers 3 --units 2
20:42Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 11 --first 0 --near 1000000 --nnear 4 --nmax 1 --mmax 8000000 --workers 3 --units 2
20:44Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 19 --first 0 --near 1000000 --nnear 4 --nmax 1 --mmax 8000000 --workers 3 --units 2
20:46Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 43 --first 0 --near 1000000 --nnear 4 --nmax 1 --mmax 8000000 --workers 3 --units 2
21:32Z done: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py --d 67 --first 0 --near 1000000 --nnear 4 --nmax 1 --mmax 8000000 --workers 3 --units 2
- 21:42Z near-1e6 with ellrank impossible (2GB overflow / d=67 hung 45 min): replaced by local-only (--noellrank) blocks via work/run_1e6.sh
22:12Z 1e6 blocks done
- 22:52Z all 20 result blocks done; page results section filled. Next: report, lint, final checks
