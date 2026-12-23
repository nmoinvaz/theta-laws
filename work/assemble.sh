#!/bin/sh
cd ~/w19
out=results/inert_262.txt
: > $out
for n in tame k3_d11 k3_d19 k3_d43 k3_d67 k3_d163a k3_d163b k4_d11 k4_d19 k4_d43 k4_d67 k4_d163; do
  [ -f work/runs/$n.txt ] && cat work/runs/$n.txt >> $out
done
wc -l $out
