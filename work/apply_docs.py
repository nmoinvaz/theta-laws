import re
import sys

res = open("/home/sprite/w53/results/duodecic_sign.txt").read()
blocks = {}
for b in res.split("## ")[1:]:
    head, _, body = b.partition("\n")
    blocks[" ".join(head.split()[-3:])] = body


def num(s):
    return int(s.replace(",", ""))


def parse(key):
    b = blocks[key]
    d = {}
    m = re.search(r"(\d+) (\w+), up to ([\d,]+): (\d+) pairs.*?, (\d+) with both U ≠ 0, B an integer at (\d+)", b)
    d["n"], d["mode"], d["top"], d["pairs"], d["nz"], d["int"] = int(m[1]), m[2], num(m[3]), int(m[4]), int(m[5]), int(m[6])
    m = re.search(r"at (\d+) of (\d+); B > 0 at (\d+), B < 0 at (\d+)", b)
    d["law"], d["pos"], d["neg"] = int(m[1]), int(m[3]), int(m[4])
    m = re.search(r"class of B/\(−3\)\^v₃ mod 3: (\d+) of (\d+)", b)
    d["law3"] = int(m[1])
    m = re.search(r"x² − 3y² at (\d+) of (\d+), with η\(B\(ψ\)\) = η\(B\(ψ⁵\)\) at (\d+)", b)
    d["TB"], d["T"], d["TBe"] = int(m[1]), int(m[2]), int(m[3])
    m = re.search(r"order 4: (\d+) of (\d+)", b)
    d["o4"] = (int(m[1]), int(m[2])) if m else None
    m = re.search(r"δ_p = .*?: (\d+) of (\d+) primes", b)
    d["dp"] = (int(m[1]), int(m[2]))
    m = re.search(r"odd power at (\d+) of (\d+)", b)
    d["norm"] = int(m[1])
    ctl = {}
    for line in b.splitlines():
        m = re.match(r"\s+(.+?): right at (\d+) of the (\d+) cases where it differs, and at (\d+) of (\d+)", line)
        if m:
            ctl[m[1]] = (int(m[2]), int(m[3]), int(m[4]), int(m[5]))
        m = re.match(r"\s+ψ̄ for ψ⁷: an integer cube at (\d+) of (\d+)", line)
        if m:
            ctl["bar"] = (int(m[1]), int(m[2]))
        m = re.match(r"\s+π_p for π̄_p: a real cube at (\d+) of (\d+)", line)
        if m:
            ctl["pi"] = (int(m[1]), int(m[2]))
    d["ctl"] = ctl
    return d


if __name__ == "__main__":
    for k in blocks:
        if k.startswith("primes") or k.startswith("pairs") or k.startswith("triples") or "12000 50000" in k or True:
            try:
                print(k, parse(k))
            except Exception as e:
                print(k, "unparsed", e)
