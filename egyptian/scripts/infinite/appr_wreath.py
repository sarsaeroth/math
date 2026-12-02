#!/usr/bin/env python3
"""Class equation of G wr S_n from that of G (exponential formula).
Classes of G wr S_n <-> functions a:(m, class c of G) -> N with sum m*a = n;
|centralizer| = prod a_{m,c}! (m |C_G(c)|)^{a_{m,c}}  (James-Kerber 4.2; Macdonald I App. B).
Prints the multiset of centralizer orders; compare with GAP (appr_wreath.g)."""
import sys
from math import factorial
from collections import Counter
from fractions import Fraction
from itertools import product

def partitions_into(items, n):
    """all multisets of 'parts' (m, i) with sum m = n; items = list of class centralizers."""
    parts = [(m, i) for m in range(1, n + 1) for i in range(len(items))]
    def rec(idx, rem):
        if rem == 0:
            yield {}
            return
        if idx == len(parts):
            return
        m, i = parts[idx]
        for a in range(rem // m + 1):
            for rest in rec(idx + 1, rem - a * m):
                d = dict(rest)
                if a: d[(m, i)] = a
                yield d
    yield from rec(0, n)

def wreath_class_equation(cents, n):
    out = Counter()
    for a in partitions_into(cents, n):
        c = 1
        for (m, i), k in a.items():
            c *= factorial(k) * (m * cents[i]) ** k
        out[c] += 1
    return out

if __name__ == '__main__':
    examples = {'C2': [2, 2], 'C3': [3, 3, 3], 'S3': [6, 3, 2]}
    for name, cents in examples.items():
        for n in (2, 3):
            ce = wreath_class_equation(cents, n)
            assert sum(Fraction(v, c) for c, v in ce.items()) == 1
            print(name, n, sorted(ce.elements()))
