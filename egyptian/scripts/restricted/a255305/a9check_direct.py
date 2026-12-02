# a9check_direct.py -- direct check that N = 12,965,534,147 is NOT a sum of distinct squarefree
# 9-prime numbers, given the bitset R8 of sums of distinct odd squarefree 8-prime numbers
# (computed independently by a9check_sums.c, dumped on [0, b(8)]).
# Any representation of the odd number N uses an odd number of distinct odd 9-items (sum y) and a
# set of distinct even 9-items; even 9-items are exactly 2*t, t an odd 8-item (bijection), so the
# even part is 2r with r in R8.  So N is representable iff some odd-size set of distinct odd
# 9-items has sum y <= N with (N - y)/2 in R8.  We enumerate ALL such sets (any odd size) by DFS.
# usage: python3 a9check_direct.py items9_all.txt R8.bin b8 N
import sys, numpy as np
items9 = [int(t) for t in open(sys.argv[1])]
R = np.fromfile(sys.argv[2], dtype=np.uint64); b8 = int(sys.argv[3]); N = int(sys.argv[4])
def inR(r):
    assert 0 <= r <= b8
    return (int(R[r >> 6]) >> (r & 63)) & 1
odd = [x for x in items9 if x % 2 == 1 and x <= N]
assert all(x % 2 == 1 for x in odd)
O1 = odd[0]
print("odd 9-items <= N:", len(odd), "smallest", O1, " N - 2*b8 =", N - 2 * b8)
sizes = {}; hits = []; ys = []
def dfs(i, cnt, s, chosen):
    if cnt % 2 == 1:
        sizes[cnt] = sizes.get(cnt, 0) + 1
        r = (N - s) // 2; assert (N - s) % 2 == 0
        if inR(r): hits.append(tuple(chosen))
        ys.append(s)
    for j in range(i, len(odd)):
        if s + odd[j] > N: break
        chosen.append(odd[j]); dfs(j + 1, cnt + 1, s + odd[j], chosen); chosen.pop()
dfs(0, 0, 0, [])
print("odd-size subsets with sum <= N, by size:", dict(sorted(sizes.items())), "total", len(ys))
print("bit check at r = b8 (y = O1):", inR(b8))
print("representations found:", hits[:5], "=>", "N IS representable" if hits else "N is NOT a sum of distinct squarefree 9-prime numbers")
