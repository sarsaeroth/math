"""Collisions of Brown class equations not explained by finite class-equation coincidences.

A collision between two amalgams A*_C B and A'*_C' B' is 'explained' if the finite data agree:
{CE(A), CE(B)} = {CE(A'), CE(B')} and CE(C) = CE(C') (CE = multiset of centralizer orders).
We list unexplained collisions for each signature type.
"""
import sys
from collections import defaultdict
from fractions import Fraction as F
from vf_analyze import parse, key_plain, key_ord, key_nc, fmt

CE, NAME = {}, {}
for line in open('vf_classeq_24.txt'):
    r = eval(line)
    CE[tuple(r[0])] = tuple(r[1])
    NAME[tuple(r[0])] = r[2]


def finite_data(r):
    return (tuple(sorted([CE[tuple(r[0])], CE[tuple(r[1])]])), CE[tuple(r[2])])


def nm(r):
    return f"{NAME[tuple(r[0])]} *_{NAME[tuple(r[2])]} {NAME[tuple(r[1])]}"


rows = parse(sys.argv[1])
for keyf, name in [(key_plain, 'plain'), (key_ord, '(ord,chi)'), (key_nc, '(ord,chi,[N:C])')]:
    b = defaultdict(list)
    for r in rows:
        b[keyf(r)].append(r)
    unexpl = []
    for k, v in b.items():
        fds = {finite_data(r) for r in v}
        if len(fds) > 1:
            unexpl.append(v)
    print(f"== {name}: {len(unexpl)} buckets with unexplained collisions")
    unexpl.sort(key=lambda v: (len(v[0][7]), max(max(r[0][0], r[1][0]) for r in v)))
    for v in unexpl[:int(sys.argv[2]) if len(sys.argv) > 2 else 12]:
        print('  k =', len(v[0][7]), 'terms', sorted(str(t[1]) for t in v[0][7]))
        seen = set()
        for r in v:
            fd = finite_data(r)
            if fd in seen:
                continue
            seen.add(fd)
            print('     ', nm(r), ' ab=', r[6], ' chi=', r[8], ' (ord,chi,nc)=',
                  [(t[0], str(t[1]), t[2]) for t in sorted(r[7])])
