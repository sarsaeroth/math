"""Sanity checks for deficit.md: proportion of elements of finite truncations G_k
whose centralizer size stays bounded (|C_{G_k}(x)| <= B) as k grows.
Limit (k->inf, then B->inf) = 1 - deficit.
(a) Rosendal's example G <= D6^N (all coords reflections, or all rotations): expect 1/2.
(b) Z/p^k x| C_{p-1} (Z_p x| Z_p^*-torsion): expect (p-2)/(p-1).
"""
import itertools
from collections import Counter

def rosendal(k):
    # D6 element (e, i): s^e r^i ; product (e1,i1)(e2,i2) = (e1+e2, (-1)^e2 i1 + i2) mod
    def mul(a, b):
        return tuple(((x[0]+y[0]) % 2, ((-1)**y[0]*x[1] + y[1]) % 3) for x, y in zip(a, b))
    els = []
    for e in (0, 1):
        for idx in itertools.product(range(3), repeat=k):
            els.append(tuple((e, i) for i in idx))
    return els, mul

def zp_cp(p, k):
    n = p**k
    # generator of the (p-1)-torsion of (Z/p^k)^*: Teichmuller lift of a primitive root
    g = next(a for a in range(2, p) if all(pow(a, (p-1)//q, p) != 1 for q in range(2, p) if (p-1) % q == 0 and all(q % r for r in range(2, q))))
    t = pow(g, p**(k-1), n)  # order p-1 element
    units = [pow(t, j, n) for j in range(p-1)]
    els = [(a, u) for a in range(n) for u in units]
    def mul(x, y):  # (a,u)(b,v) = (a + u b, u v)
        return ((x[0] + x[1]*y[0]) % n, (x[1]*y[1]) % n)
    return els, mul

def bounded_fraction(els, mul, B):
    cnt = 0
    for x in els:
        c = sum(1 for y in els if mul(x, y) == mul(y, x))
        if c <= B:
            cnt += 1
    return cnt / len(els)

if __name__ == "__main__":
    for k in range(1, 6):
        els, mul = rosendal(k)
        print("Rosendal k=%d |G|=%d frac(|C|<=6)=%.4f" % (k, len(els), bounded_fraction(els, mul, 6)))
    for p in (3, 5, 7):
        for k in range(1, 4):
            els, mul = zp_cp(p, k)
            if len(els) > 3000: break
            print("Z/%d^%d x| C_%d  frac(|C|<=%d)=%.4f  (pred %.4f)" % (p, k, p-1, p-1, bounded_fraction(els, mul, p-1), (p-2)/(p-1)))
