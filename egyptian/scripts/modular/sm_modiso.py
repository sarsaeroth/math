"""Load (S,T) of D(G) from sm_data/S_n_i.txt, check modularity, and test whether two modular data
are equal up to a permutation of simples (fixing nothing a priori; the unit is forced by S_{0i}>0 max-row argument
-- we simply search over all permutations compatible with WL colour refinement).
Usage: python3 sm_modiso.py n i n' i'   """
import sys, ast
import numpy as np

def load(n, i):
    L = open(f'sm_data/S_{n}_{i}.txt').read().strip().split('\n')
    lab = ast.literal_eval(L[0].replace(' ', ''))
    T = np.array([complex(*z) for z in ast.literal_eval(L[1].replace(' ', ''))])
    S = np.array([[complex(*z) for z in ast.literal_eval(r.replace(' ', ''))] for r in L[2:]])
    return lab, S, T

def check(S, T):
    k = len(T)
    I = np.eye(k)
    Td = np.diag(T)
    assert np.allclose(S, S.T), 'S not symmetric'
    assert np.allclose(S @ S.conj().T, I), 'S not unitary'
    ST3 = np.linalg.matrix_power(S @ Td, 3)
    assert np.allclose(ST3, S @ S), '(ST)^3 != S^2'
    return True

def key(z):
    return (round(z.real, 6) + 0.0, round(z.imag, 6) + 0.0)

def refine(S, T, col):
    k = len(T)
    while True:
        sig = [(col[i], tuple(sorted((col[j], key(S[i, j])) for j in range(k)))) for i in range(k)]
        vals = sorted(set(sig))
        new = [vals.index(s) for s in sig]
        if len(set(new)) == len(set(col)):
            return new, vals
        col = new

def initial(S, T):
    return [hash((key(T[i]), key(S[0, i]), key(S[i, i]))) for i in range(len(T))]

def iso(S1, T1, S2, T2):
    """Return a permutation p with S2[p[i],p[j]] = S1[i,j], T2[p[i]] = T1[i], or None. Unit must go to unit
    (both index 0) since S_{0i} = d_i/D and the unit is the unique simple with all S_{0i} real positive and maximal row."""
    k = len(T1)
    if len(T2) != k: return None
    # joint refinement on disjoint union
    import itertools
    def joint(c1, c2):
        S = np.zeros((2 * k, 2 * k), complex); S[:k, :k] = S1; S[k:, k:] = S2
        T = np.concatenate([T1, T2])
        BIG = complex(99, 99)
        S[:k, k:] = BIG; S[k:, :k] = BIG
        col, _ = refine(S, T, c1 + c2)
        return col[:k], col[k:]
    c1 = initial(S1, T1); c2 = initial(S2, T2)
    c1[0] = c2[0] = -1  # unit
    c1, c2 = joint(c1, c2)
    if sorted(c1) != sorted(c2): return None
    sys.setrecursionlimit(10000)
    def search(c1, c2, depth=0):
        if sorted(c1) != sorted(c2): return None
        if len(set(c1)) == k:
            p = [c2.index(c) for c in c1]
            if np.allclose(S2[np.ix_(p, p)], S1) and np.allclose(T2[p], T1): return p
            return None
        # pick a non-singleton colour class
        from collections import Counter
        cnt = Counter(c1)
        c = min((x for x in cnt if cnt[x] > 1), key=lambda x: cnt[x])
        i = c1.index(c)
        for j in [j for j in range(k) if c2[j] == c]:
            d1 = list(c1); d2 = list(c2); d1[i] = d2[j] = 10 ** 9 + depth
            e1, e2 = joint(d1, d2)
            r = search(e1, e2, depth + 1)
            if r is not None: return r
        return None
    return search(c1, c2)

if __name__ == '__main__':
    a = list(map(int, sys.argv[1:5]))
    l1, S1, T1 = load(a[0], a[1]); l2, S2, T2 = load(a[2], a[3])
    check(S1, T1); check(S2, T2)
    p = iso(S1, T1, S2, T2)
    print(f'{a[0]}#{a[1]} vs {a[2]}#{a[3]}: rank {len(T1)},{len(T2)}; modular data equal: {p is not None}')
