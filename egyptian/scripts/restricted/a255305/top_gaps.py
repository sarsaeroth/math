# Structure of non-representables near the top for odd j-item subset sums,
# and the equality condition for a(k) = O1(k) + 2 b(k-1).
import numpy as np, sys
from math import prod
from sympy import primerange
from bk import items_k
ODD_PR = list(primerange(3, 400))
def R_bits(items, L):
    bits = np.zeros(L+1, dtype=bool); bits[0] = True
    for x in items:
        if x > L: break
        bits[x:] |= bits[:L+1-x]
    return bits
if __name__ == "__main__":
    j = int(sys.argv[1]); L = int(sys.argv[2])
    it = items_k(j, L, odd=True)
    R = R_bits(it, L)
    b = int(np.nonzero(~R)[0][-1])
    D = b - np.nonzero(~R[:b+1])[0][::-1]          # D = {d : b-d not representable}, ascending
    k = j+1; O1 = prod(ODD_PR[:k]); N = O1 + 2*b
    Y = items_k(k, N, odd=True)                    # odd k-items <= N
    E = [(y-O1)//2 for y in Y]
    Dset = set(D.tolist())
    print(f"j={j} b={b} #nonrep<=b={len(D)}  k={k} O1={O1} N={N} #odd k-items<=N={len(Y)}")
    print("  smallest D:", D[:40].tolist())
    print("  E (single odd items):", E[:40], "all in D:", all(e in Dset for e in E))
    print("  odd j-items (first 15):", it[:15])
