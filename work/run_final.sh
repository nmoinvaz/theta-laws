#!/bin/zsh
cd ~/w8/laws
RUN=(nice -n 10 uv run --with numpy --with sympy --with cypari2 python -W ignore)
{ ${RUN[@]} inert_256_fit.py 2>&1 | grep -v "stack size"
  ${RUN[@]} inert_256_fit.py --pairs 11:19 11:29 19:31 19:53 43:37 43:71 67:41 67:79 163:11 163:23 2>&1 | grep -v "stack size"
  ${RUN[@]} inert_256_fit.py --which 2>&1 | grep -v "stack size"; } > ~/w8/results/inert_256_fit.txt
date -u > ~/w8/work/final_fit_done.txt
{ ${RUN[@]} inert_256_proof.py --X 2000000 2>&1 | grep -v "stack size"; } > ~/w8/results/inert_256_proof_main.txt
date -u > ~/w8/work/final_proof_main_done.txt
{ ${RUN[@]} inert_256_proof.py --X 1000000 --pairs 11:19 11:29 19:31 19:53 43:37 43:71 67:41 67:79 163:11 163:23 2>&1 | grep -v "stack size"; } > ~/w8/results/inert_256_proof_extra.txt
date -u > ~/w8/work/final_proof_extra_done.txt
