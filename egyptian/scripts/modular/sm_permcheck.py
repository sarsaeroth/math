"""Compare the D(G) modular representation (S,T from sm_smat.g) with the permutation representation of
SL2(Z) on X = commuting pairs / conjugation (s:(a,b)->(b,a^-1), t:(a,b)->(a,ab)), via traces of all words of length <= L
in s, t, s^-1, t^-1.  Equal traces on all words of the finite image => equivalent representations."""
import sys, itertools, ast
import numpy as np
from sm_modiso import load, check
def perm_mat(img):
    k = len(img); M = np.zeros((k, k))
    for i, j in enumerate(img): M[j - 1, i] = 1
    return M
for g in sys.argv[1:]:
    n, i = map(int, g.split(','))
    lab, S, T = load(n, i); check(S, T)
    L = open(f'sm_data/P_{n}_{i}.txt').read().split('\n')
    s = perm_mat(ast.literal_eval(L[0].replace(' ', ''))); t = perm_mat(ast.literal_eval(L[1].replace(' ', '')))
    A = {'S': np.diag(T) * 0 + S, 'T': np.diag(T)}
    A['s'] = A['S'].conj().T; A['t'] = A['T'].conj().T
    B = {'S': s, 'T': t, 's': s.T, 't': t.T}
    bad = 0; tot = 0
    for Lw in range(1, 9):
        for w in itertools.product('STst', repeat=Lw):
            MA = np.eye(len(T)); MB = np.eye(len(T))
            for c in w: MA = MA @ A[c]; MB = MB @ B[c]
            tot += 1
            if abs(np.trace(MA) - np.trace(MB)) > 1e-6: bad += 1
    print(f'{n}#{i}: rank {len(T)}, words {tot}, trace mismatches {bad}')
