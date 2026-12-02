# Check of the exact equality criterion for a(k) = O1(k) + 2 b(k-1), j = k-1, using the bitset R'
# of subset sums of odd j-items (dumped by oddsum.c, or computed with numpy for small j).
# N = O1 + 2b is non-representable  <=>  for every sum y of an ODD number of distinct odd k-items
# with y <= N:  b - (y - O1)/2  is not in R'.
# Each odd item sum e := (y-O1)/2 is classified as
#   Z: e = 0 (y = O1);  T: e in R' via 1 or 2 items all > b - e (then b-e notin R' by the exchange lemma);
#   B: e in R' otherwise (for >20000 sums, multi-item sums in R' are all put in B);  C: e notin R'.
# Also counts X = {r in R' cap [0,b] : b - r in R'} (the "exceptional" self-complementary pairs).
import sys, numpy as np
from math import prod
from itertools import combinations
from sympy import primerange
from bk import items_k
ODD = list(primerange(3, 400))
def load(j, path=None, L=None):
    if path:
        a = np.memmap(path, dtype=np.uint64, mode="r"); return a
    it = items_k(j, L, odd=True)
    bits = np.zeros(L+1, dtype=bool); bits[0] = True
    for x in it: bits[x:] |= bits[:L+1-x]
    pad = (-len(bits)) % 64
    return np.packbits(np.concatenate([bits, np.zeros(pad, bool)]), bitorder='little').view(np.uint64)
def bit(a, i): return bool((int(a[i >> 6]) >> (i & 63)) & 1)
def bits_range(a, lo, hi):   # bool array of positions [lo, hi)
    w0, w1 = lo >> 6, (hi >> 6) + 1
    u = np.unpackbits(a[w0:w1].view(np.uint8), bitorder='little').astype(bool)
    return u[lo - (w0 << 6): hi - (w0 << 6)]
def lastzero(a, L):
    CH = 1 << 26; hi = L + 1
    while hi > 0:
        lo = max(0, hi - CH); z = np.nonzero(~bits_range(a, lo, hi))[0]
        if len(z): return lo + int(z[-1])
        hi = lo
def count_X(a, b):
    CH = 1 << 26; cnt = 0; ex = []
    for lo in range(0, b + 1, CH):
        hi = min(b + 1, lo + CH)
        A = bits_range(a, lo, hi); Bv = bits_range(a, b - hi + 1, b - lo + 1)[::-1]
        both = np.nonzero(A & Bv)[0]
        cnt += len(both); ex += (lo + both[:20]).tolist() if len(ex) < 20 else []
    return cnt, ex[:20]
if __name__ == "__main__":
    j = int(sys.argv[1]); path = sys.argv[2] if len(sys.argv) > 2 and sys.argv[2] != '-' else None
    Lsmall = {1: 3000, 2: 3000, 3: 30000, 4: 400000, 5: 600000, 6: 12000000}
    a = load(j, path, Lsmall.get(j))
    Lbits = Lsmall[j] if path is None else len(a) * 64 - 1
    b = int(sys.argv[3]) if len(sys.argv) > 3 else lastzero(a, Lbits)
    assert not bit(a, b)
    k = j + 1; O1 = prod(ODD[:k]); N = O1 + 2 * b
    Y = items_k(k, N, odd=True)
    itemsj = items_k(j, b, odd=True); S = set(itemsj)
    sums = [((y,), y) for y in Y]
    for t in (3, 5, 7):
        if sum(Y[:t]) > N: break
        for c in combinations(Y, t):
            s = sum(c)
            if s <= N: sums.append((c, s))
    cls = {'Z': [], 'T': [], 'B': [], 'C': []}; bad = []
    for c, y in sums:
        e = (y - O1) // 2
        if bit(a, b - e): bad.append((c, e))
        if e == 0: cls['Z'].append(e); continue
        if not bit(a, e): cls['C'].append(e); continue
        if len(c) > 1 and len(sums) > 20000: cls['B'].append(e); continue   # skip T-test for many multi-item sums
        import bisect
        big = itemsj[bisect.bisect_right(itemsj, b - e):bisect.bisect_right(itemsj, e)]
        bs = set(big)
        if e in bs or any((e - u) in bs and e - u != u for u in big): cls['T'].append(e)
        else: cls['B'].append(e)
    nX, exX = count_X(a, b)
    nR = int(sum(bits_range(a, 0, b + 1)))
    print(f"j={j} b={b} k={k} O1={O1} N={N} #odd k-items<=N={len(Y)} #odd-count sums<=N={len(sums)} "
          f"(#with >=3 items: {len(sums)-len(Y)})")
    print(f"  |R' cap [0,b]|={nR}  |X|={nX}  smallest X: {exX[:10]}")
    for kk in 'ZTBC': print(f"  class {kk}: {len(cls[kk])}  {sorted(cls[kk])[:12]}")
    print("  VIOLATIONS (b-e in R'):", bad[:10], "=> equality", "FAILS" if bad else "HOLDS")
