#!/bin/bash
cd ~/w21
R="uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py"
out=work/local2/results.txt
: > $out
run() { echo "## $R $*" >> $out; s=$(date +%s); nice -n 10 $R "$@" 2>&1 | grep -v "PARI stack" >> $out; echo "## exit $? $(( $(date +%s)-s )) s" >> $out; }
run --k 1 --Q 200 --allalpha --stretch --workers 3
run --k 2 --pairs259 --nmax 4000 --nmax4 8000 --stretch --workers 3
run --k 3 --r4 3 --workers 3 --stretch
echo ALLDONE >> $out
