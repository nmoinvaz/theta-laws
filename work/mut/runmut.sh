#!/bin/zsh
for m in m1 m2 m3a m3b m4; do
  cd ~/w7/work/mut/$m
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python -W ignore inert_255_proof.py --X 20000 --workers 1 > ../$m.out 2>&1
  echo "exit $?" >> ../$m.out
done
