import json
def loadk(d, qmax=10**9):
    out = {}
    for line in open(f"/home/sprite/w20/work/kdata_{d}.jsonl"):
        r = json.loads(line)
        if r["q"] <= qmax: out[r["q"]] = int(r["r"][2] == 2)
    return out
