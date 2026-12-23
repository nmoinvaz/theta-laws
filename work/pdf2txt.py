import sys, pymupdf
for f in sys.argv[1:]:
    d = pymupdf.open(f)
    open(f[:-4] + ".txt", "w").write("\n".join(f"=== page {i+1}\n" + p.get_text() for i, p in enumerate(d)))
