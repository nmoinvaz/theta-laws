#!/bin/bash
cd ~/w21
R="uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py"
run() { name=$1; shift; s=$(date +%s); echo "## $R $*" > work/rerun/$name.txt; nice -n 10 $R "$@" >> work/rerun/$name.txt 2>&1; echo "$name exit $? $(( $(date +%s)-s ))s" >> work/rerun/times.txt; }
run tame --tame
run d11 --d 11 --r4 3 --bsd --workers 3
run d43 --d 43 --r4 3 --bsd --workers 3
run k4d43 --d 43 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3
echo done >> work/rerun/times.txt
