# Parse a continuum V<k>g_params.txt (decimal strings kept verbatim).
import re
def read(path):
    L = open(path).read().split('\n'); k = int(re.search(r'k=(\d+)', L[0]).group(1))
    d = L[2].split(); a = L[4].split(); b = L[6].split(); g1 = L[8].split()
    g = [L[10 + 2 * i].split() for i in range(k - 2)]
    assert len(a) == len(b) == k - 2 and len(g1) == 121 and all(len(x) == 151 for x in g), (len(a), len(g1))
    for i in range(k - 2): assert L[9 + 2 * i].startswith(f'gamma_{i+2},j')
    return dict(k=k, d=d, a=a, b=b, g1=g1, g=g, h1='0.1', u0='-6', du='0.1', h='0.04', c0='-3', dc='0.04', tau='0.01')
