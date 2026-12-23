#!/bin/sh
cd ~/w19
R="nice -n 10 uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py"
run() { name=$1; shift; echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py $*" > work/runs/$name.txt; $R "$@" 2>&1 | grep -v "PARI stack size" >> work/runs/$name.txt; echo "done $name $(date -u +%T)" >> work/runs/progress.txt; }
run tame --tame
run k3_d11 --d 11 --r4 3 --bsd --workers 3
run k3_d19 --d 19 --r4 3 --bsd --workers 3
run k3_d43 --d 43 --r4 3 --bsd --workers 3
run k3_d67 --d 67 --r4 3 --bsd --workers 3
run k3_d163a --d 163 --r4 3 --limit 55 --bsd --workers 3
run k3_d163b --d 163 --skip 55 --bsd --workers 3
for d in 11 19 43 67 163; do
run k4_d$d --d $d --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3
done
