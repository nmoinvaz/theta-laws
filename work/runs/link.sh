#!/bin/zsh
cd ~/w46/laws
export PYTHONPATH=.
D=../work/dumps
link() {
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part link --d $1 --dumps 'SPIN_{d}_a.json' 'SPIN_{d}_b.json'" > ../work/runs/link_$1.log
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part link --d $1 --dumps $D/SPIN_{d}_a.json $D/SPIN_{d}_b.json 2>&1 | grep -v "PARI stack" >> ../work/runs/link_$1.log
}
link 11 &
link 19 &
link 43 &
link 67 &
wait
link 163
