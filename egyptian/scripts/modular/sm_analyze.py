"""Analyse the two-level Egyptian arrays A(G) of D(G) produced by sm_array.g.
Invariants (all multisets, sorted tuples):
  CE      class equation  {|C(x)|}
  DEG     degree equation of G (x=1 block)
  FP      Frobenius-Perron dims of simples of Z(Vec_G): d=|G| dim(rho)/|C(x)|   (= |G| * |S_{0i}|)
  FPT     pairs (d, theta)   [first row of S + diagonal of T: a modular-data invariant]
  AP      pairs (|C(x)|, dim rho)                       (the two-level array A(G))
  AB      blocks (|C(x)|, sorted degree list)            (block-structured array)
  APT     triples (|C(x)|, dim rho, theta)
  ABT     blocks (|C(x)|, |x|, sorted [(dim, theta)])
theta stored as reduced fraction k/|x| in Q/Z.
"""
import sys, glob, re, ast
from fractions import Fraction
from collections import defaultdict

def load(files):
    data = {}
    for f in files:
        for line in open(f):
            line = line.strip()
            if not line: continue
            n, i, rest = line.split(' ', 2)
            B = ast.literal_eval(rest.replace(' ', ''))
            data[(int(n), int(i))] = B
    return data

def invariants(n, B):
    th = lambda k, o: Fraction(k, o)
    inv = {}
    inv['CE'] = tuple(sorted(c for c, o, r in B))
    inv['DEG'] = tuple(sorted(d for d, k in [b for b in B if b[1] == 1][0][2]))
    inv['FP'] = tuple(sorted(Fraction(n * d, c) for c, o, r in B for d, k in r))
    inv['FPT'] = tuple(sorted((Fraction(n * d, c), th(k, o)) for c, o, r in B for d, k in r))
    inv['AP'] = tuple(sorted((c, d) for c, o, r in B for d, k in r))
    inv['AB'] = tuple(sorted((c, tuple(sorted(d for d, k in r))) for c, o, r in B))
    inv['APT'] = tuple(sorted((c, d, th(k, o)) for c, o, r in B for d, k in r))
    inv['ABT'] = tuple(sorted((c, o, tuple(sorted((d, th(k, o)) for d, k in r))) for c, o, r in B))
    inv['RANK'] = sum(len(r) for c, o, r in B)
    return inv

def classes(data, key, orders=None):
    by = defaultdict(list)
    for (n, i), B in data.items():
        if orders and n not in orders: continue
        by[(n, invariants(n, B)[key])].append(i)
    return by

if __name__ == '__main__':
    data = load(sorted(glob.glob('sm_data/arr_*.txt')))
    for (n, i), B in data.items():   # identity check: sum dim^2/|C|^2 = 1 and block sums = class eq
        assert sum(Fraction(d * d, c * c) for c, o, r in B for d, k in r) == 1
        assert all(sum(d * d for d, k in r) == c for c, o, r in B)
    print('identity verified for', len(data), 'groups; orders', min(n for n, i in data), '..', max(n for n, i in data))
    INV = {g: invariants(g[0], B) for g, B in data.items()}
    keys = ['CE', 'DEG', 'FP', 'FPT', 'AP', 'AB', 'APT', 'ABT']
    ords = sorted(set(n for n, i in data))
    # number of distinct values per order for each invariant
    print('order  #groups  ' + '  '.join(keys))
    tot = defaultdict(int)
    for n in ords:
        gs = [g for g in INV if g[0] == n]
        row = [len(set(INV[g][k] for g in gs)) for k in keys]
        for k, v in zip(keys, row): tot[k] += v
        tot['N'] += len(gs)
        if len(gs) >= 5: print(f'{n:5d} {len(gs):7d}  ' + '  '.join(f'{v:4d}' for v in row))
    print('TOTAL', tot['N'], ' '.join(f'{k}={tot[k]}' for k in keys))
    # collisions of the finest invariant
    print('\nPairs/sets with equal ABT (finest):')
    by = defaultdict(list)
    for g in INV: by[(g[0], INV[g]['ABT'])].append(g[1])
    coll = [(n, v) for (n, _), v in by.items() if len(v) > 1]
    print(len(coll), 'collision sets; involving orders', sorted(set(n for n, v in coll)))
    for n, v in sorted(coll):
        if n < 128: print(n, v)
