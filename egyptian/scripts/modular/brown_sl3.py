#!/usr/bin/env python3
"""
brown_sl3.py -- Brown's class equation for SL3(Z).

chi(SL3 Z) = zeta(-1) zeta(-2) = 0 (Harder), and H^*(SL3 Z; Q) = Q (Soule 1978), so Brown predicts
    sum over non-trivial torsion classes (gamma) of chi(C(gamma)) = 1.
Non-central torsion in SL3(Z) has char poly (x-1)*Phi with Phi in {(x+1)^2, Phi3, Phi4, Phi6}
(det = 1 forces eigenvalue 1).  GL3(Z)-classes = iso classes of Z[x]/(charpoly)-lattices
(Reiner; = the cyclic arithmetic crystal classes 2:P2,C2; 3:P3,R3; 4:P4,I4; 6:P6), and since -I is
central of det -1, GL3-classes = SL3-classes.  Lattice invariant: rank of (A - I) mod p.
Centralizers (hand computation in brown.md, checked here numerically):
   P2 = Z+ + Z-^2      : C = GL2(Z)                     chi = -1/24
   C2 = Z[C2] + Z-     : C = {B in GL2(Z): Bv=v mod 2}  chi = 3 * (-1/24) = -1/8
   P3 = Z + Z[w]       : C = mu6                        1/6
   R3 = Z[C3]          : C = C3                         1/3
   P4 = Z + Z[i]       : C = mu4                        1/4
   I4 = Z[x]/((x-1)(x^2+1)) : C = mu4                   1/4
   P6 = Z + Z[-w]      : C = mu6                        1/6
"""
import itertools
import numpy as np
from fractions import Fraction as Fr
import sympy as sp

x = sp.symbols('x')
def charpoly(A):
    a = -np.trace(A)
    b = (A[0,0]*A[1,1] - A[0,1]*A[1,0] + A[0,0]*A[2,2] - A[0,2]*A[2,0] + A[1,1]*A[2,2] - A[1,2]*A[2,1])
    c = -int(round(np.linalg.det(A)))
    return (int(a), int(b), c)

CP = {(1, -1, -1): ('2', 2),      # (x-1)(x+1)^2 = x^3 + x^2 - x - 1
      (0, 0, -1): ('3', 3),       # (x-1)(x^2+x+1) = x^3 - 1
      (-1, 1, -1): ('4', 2),      # (x-1)(x^2+1) = x^3 - x^2 + x - 1
      (-2, 2, -1): ('6', 3)}      # (x-1)(x^2-x+1) = x^3 - 2x^2 + 2x - 1

def rank_modp(M, p):
    # Gaussian elimination over F_p
    M = [[int(v) % p for v in row] for row in M.tolist()]
    r = 0
    for c in range(3):
        piv = next((i for i in range(r, 3) if M[i][c]), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(v * inv) % p for v in M[r]]
        for i in range(3):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(3)]
        r += 1
    return r

NAME = {('2', 0): 'P2', ('2', 1): 'C2', ('3', 1): 'P3', ('3', 2): 'R3', ('4', 1): 'P4', ('4', 2): 'I4', ('6', 2): 'P6'}

def classify(A):
    cp = charpoly(A)
    if cp not in CP: return None
    o, p = CP[cp]
    if o == '2' and not (A @ A == np.eye(3, dtype=int)).all():
        return None   # (x-1)(x+1)^2 with a Jordan block: infinite order
    return NAME.get((o, rank_modp(A - np.eye(3, dtype=int), p)), f'?{o}')

def main(B=1):
    rng = range(-B, B + 1)
    reps = {}
    count = {}
    I = np.eye(3, dtype=int)
    for e in itertools.product(rng, repeat=9):
        A = np.array(e, dtype=int).reshape(3, 3)
        if int(round(np.linalg.det(A))) != 1: continue
        t = classify(A)
        if t is None: continue
        # verify finite order
        o = {'P2': 2, 'C2': 2, 'P3': 3, 'R3': 3, 'P4': 4, 'I4': 4, 'P6': 6}[t]
        assert (np.linalg.matrix_power(A, o) == I).all(), (A, t)
        count[t] = count.get(t, 0) + 1
        reps.setdefault(t, A)
    print(f"finite-order elements of SL3(Z) with entries in [-{B},{B}] by lattice type:", count)
    # canonical involution reps with saturated L- basis visible
    reps['P2'] = np.array([[1, 0, 0], [0, -1, 0], [0, 0, -1]])
    reps['C2'] = np.array([[0, 1, 0], [1, 0, 0], [0, 0, -1]])
    reps['P3'] = np.array([[1, 0, 0], [0, 0, -1], [0, 1, -1]])
    reps['R3'] = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    reps['P4'] = np.array([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
    reps['I4'] = np.array([[0, 0, 1], [1, 0, -1], [0, 1, 1]])     # companion of x^3 - x^2 + x - 1
    reps['P6'] = np.array([[1, 0, 0], [0, 0, -1], [0, 1, 1]])
    for t, A in reps.items():
        assert classify(A) == t, t
    # centralizers: enumerate commuting elements of SL3(Z) with entries in [-2,2]
    allm = None
    res = {}
    for t, A in sorted(reps.items()):
        # integral commutant: solve AX = XA over Z -> lattice; enumerate small coordinates
        X = sp.Matrix(3, 3, sp.symbols('a0:9'))
        sol = sp.Matrix(A.tolist()) * X - X * sp.Matrix(A.tolist())
        lin = sp.linsolve(list(sol), list(X))
        (gen,) = lin
        free = sorted(set().union(*[g.free_symbols for g in gen]), key=str)
        Mfun = sp.lambdify(free, sp.Matrix(3, 3, list(gen)), 'numpy')
        cent = []
        rngc = range(-4, 5)
        for vals in itertools.product(rngc, repeat=len(free)):
            M = np.array(Mfun(*vals), dtype=float)
            if not np.allclose(M, np.round(M)): continue
            M = np.round(M).astype(int)
            if int(round(np.linalg.det(M))) == 1:
                cent.append(M)
        if t in ('P2', 'C2'):
            # action on L- = ker(A+I): compute image in GL2(F2) of the small elements found
            Lm = sp.Matrix((A + I).tolist()).nullspace()
            Lm = sp.Matrix.hstack(*Lm)   # for the canonical reps this is a Z-basis of L- = ker(A+I) ∩ Z^3
            assert all(v.is_integer for v in Lm)
            imgs = set()
            for M in cent:
                Ms = sp.Matrix(M.tolist())
                # coordinates of M*basis in basis (Lm has full column rank 2)
                C = (Lm.T * Lm).inv() * Lm.T * Ms * Lm
                imgs.add(tuple(int(v) % 2 for v in C))
            idx = Fr(6, len(imgs))
            chi = Fr(-1, 24) * idx
            res[t] = chi
            print(f"  {t}: rep {A.tolist()}  centralizer -> subgroup of GL2(Z) with image of order {len(imgs)} in GL2(F2); "
                  f"index {idx}, chi = {chi}  (#small elements {len(cent)})")
        else:
            res[t] = Fr(1, len(cent))
            print(f"  {t}: rep {A.tolist()}  |C| = {len(cent)}  -> 1/{len(cent)}")
    tot = sum(res.values())
    print(f"Brown: chi(SL3Z)=0 + sum = {' + '.join(str(v) for v in res.values())} = {tot}   (chibar(SL3 Z) = 1)")

if __name__ == '__main__':
    main(1)
