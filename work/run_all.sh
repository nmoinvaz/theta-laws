#!/bin/zsh
cd ~/w23
out=work/inert_local2_new.txt
: > $out
for args in "--k 1 --Q 200 --allalpha --stretch --workers 3" "--k 2 --pairs259 --nmax 4000 --nmax4 8000 --stretch --workers 3" "--k 3 --r4 3 --stretch --workers 3"; do
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py $args" >> $out
  (nice -n 10 uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py ${=args} 2>&1 | grep -v "^PARI") >> $out
done
echo finished >> $out
