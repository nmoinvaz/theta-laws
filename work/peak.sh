#!/bin/bash
# usage: peak.sh FILE ; prints elapsed seconds and peak RSS (MB) of lean, sampled every 0.1 s
cd ~/w33/lean
start=$(date +%s%N)
~/leancheck.sh "$1" 10 > /tmp/peak_out.txt 2>&1 &
pid=$!
peak=0
while kill -0 $pid 2>/dev/null; do
  r=$(ps -C lean -o rss= | awk '{s+=$1} END {print s+0}')
  [ "$r" -gt "$peak" ] && peak=$r
  sleep 0.1
done
end=$(date +%s%N)
echo "$1: $(( (end-start)/1000000 )) ms s, peak $((peak/1024)) MB; $(tail -1 /tmp/peak_out.txt)"
grep -c "sorry" /tmp/peak_out.txt | sed 's/^/sorry lines: /'
