#!/bin/zsh
cd ~/w25/laws
for args in "--k 1 --Q 200 --stretch" "--k 2 --stretch" "--k 3 --Q 60 --r4 3 --stretch"; do
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part b1 $args" 
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_base.py --part b1 ${=args} 2>&1 | grep -v "PARI stack"
done
