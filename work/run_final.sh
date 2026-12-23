#!/bin/zsh
cd ~/w25/laws
out=../results/inert_base.txt
: > $out
for args in "--part algebra" "--part sweep256 --Q 1000" "--part classes --k 1 --Q 200 --ntw 6" "--part classes --k 3 --Q 60 --r4 2 --ntw 6 --ntw4 12" "--part b1 --k 1 --Q 200 --stretch" "--part b1 --k 2 --stretch" "--part b1 --k 3 --Q 60 --r4 3 --stretch"; do
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py $args" >> $out
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_base.py ${=args} 2>&1 | grep -v "PARI stack" >> $out
done
echo done >> ../work/run_final.done
