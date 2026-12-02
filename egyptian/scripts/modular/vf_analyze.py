"""Analyze Brown class equations of amalgams / HNN extensions produced by vf_amalgams.g / vf_hnn.g.

Line format (amalgams): [idA, idB, idC, a, b, i, abelinv, [[ord, chi, nc], ...], chi(Gamma), b1s]
"""
import re, sys
from fractions import Fraction as F
from collections import defaultdict


def parse(path):
    rows = []
    for line in open(path):
        line = line.strip()
        if not line.startswith('[['):
            continue
        s = re.sub(r'(-?\d+)/(\d+)', r'F(\1,\2)', line)
        rows.append(eval(s, {'F': F}))
    return rows


def key_plain(r):
    return tuple(sorted(t[1] for t in r[7]))


def key_ord(r):
    return tuple(sorted((t[0], t[1]) for t in r[7]))


def key_nc(r):
    return tuple(sorted(tuple(t) for t in r[7]))


def verts(r):
    return tuple(sorted([tuple(r[0]), tuple(r[1])]))


def report(rows, keyf, name, show=8):
    buckets = defaultdict(list)
    for r in rows:
        buckets[keyf(r)].append(r)
    coll = {k: v for k, v in buckets.items() if len(v) > 1}
    cert = {k: v for k, v in coll.items() if len({verts(r) for r in v}) > 1}
    chidiff = {k: v for k, v in coll.items() if len({r[8] for r in v}) > 1}
    print(f"== {name}: {len(rows)} groups, {len(buckets)} distinct signatures, "
          f"{len(coll)} colliding buckets ({sum(len(v) for v in coll.values())} groups); "
          f"{len(cert)} buckets with different vertex groups (certified non-iso); "
          f"{len(chidiff)} buckets where chi(Gamma) differs")
    return buckets, coll, cert, chidiff


def fmt(r):
    return (f"{tuple(r[0])}*_{tuple(r[2])}{tuple(r[1])} [{r[3]},{r[4]},{r[5]}] ab={r[6]} chi={r[8]} "
            f"terms={[(t[0], str(t[1]), t[2]) for t in sorted(r[7])]}")


if __name__ == '__main__':
    rows = parse(sys.argv[1])
    for keyf, name in [(key_plain, 'plain multiset {chi(C)}'), (key_ord, '(ord, chi)'),
                       (key_nc, '(ord, chi, [N:C])')]:
        b, coll, cert, chidiff = report(rows, keyf, name)
        # bucket with most groups
        big = sorted(coll.values(), key=len, reverse=True)[:3]
        for v in big:
            print('  largest bucket size', len(v), ':', [str(x) for x in sorted(keyf(v[0]) if keyf is key_plain else [t[1] for t in keyf(v[0])])])
        for k, v in list(chidiff.items())[:3]:
            print('  chi differs:')
            for r in v[:4]:
                print('    ', fmt(r))
        # certified collisions including both identity term and abelianization equal
        strong = [v for v in cert.values()
                  if any(r1[8] == r2[8] and sorted(r1[6]) == sorted(r2[6]) and verts(r1) != verts(r2)
                         for r1 in v for r2 in v)]
        print(f"  certified buckets with a pair sharing chi(Gamma) and abelianization: {len(strong)}")
        for v in strong[:3]:
            for r in v[:4]:
                print('    ', fmt(r))
    # PSL2Z
    psl = (F(-1, 6), F(1, 3), F(1, 3), F(1, 2))
    b = defaultdict(list)
    for r in rows:
        b[key_plain(r)].append(r)
    print('== PSL2Z bucket:')
    for r in b[tuple(sorted(psl))]:
        print('   ', fmt(r))
