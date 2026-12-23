#!/bin/zsh
cd ~/w34/laws
for d in 163 43 19 67; do
  ( time nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part test --d $d --dump ../work/field ) > ../work/test$d.txt 2>&1
done
( time nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part test --d 11 --dump ../work/field --sections groups,fits ) > ../work/test11a.txt 2>&1
( time nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part test --d 11 --dump ../work/field --sections groups,scans ) > ../work/test11b.txt 2>&1
echo done > ../work/tests_done.txt
