#!/bin/zsh
cd ~/w7/work
for cfg in "11 13 60000" "19 13 60000" "43 19 100000"; do
  a=(${=cfg})
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python -W ignore fit_sel.py $a[1] $a[2] $a[3] > selA_$a[1]_$a[2].txt 2>&1
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python -W ignore fit_sel2.py $a[1] $a[2] $a[3] > selB_$a[1]_$a[2].txt 2>&1
done
