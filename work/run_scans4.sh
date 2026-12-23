#!/bin/zsh
cd ~/w34/laws
while ! grep -q "^done" ../work/scan_log2.txt; do sleep 10; done
mv ../work/field_67.txt ../work/old_field_67b.txt
rm -f ../work/field_19.txt
for d in 19 67; do
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part scan --d $d --qlo 1 --qhi 3000000 --workers 3 --dump ../work/field_$d.txt 2>&1 | grep -v "^PARI stack" >> ../work/scan_log4.txt
done
echo done >> ../work/scan_log4.txt
