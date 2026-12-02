"""Verify the class-number fixed-point formula and quotient genera against PARI.

Independent side: Atkin-Lehner eigenvalues of newforms (PARI mfatkineigenvalues, al_pari_eigs.gp
-> al_data/eigs_*.txt), extended to S_2(Gamma0(N)) by the oldform rule
  tr(w_Q | old from level L) = eps_{Q_L}(f) * prod_{p | N/L, p | Q} [v_p(N/L) even]
                                           * prod_{p | N/L, p not | Q} (v_p(N/L)+1).
Checks, for every N <= NMAX:
  (a) tr(w_1) = g0(N);
  (b) Lefschetz: #Fix(w_Q on X0(N)) [class numbers + cusps] = 2 - 2 tr(w_Q | S_2)   for every Q || N;
  (c) for every subgroup H of the AL group: g(X0(N)/H) from the signature/Brown equation
      = dim S_2^H = (1/|H|) sum_{Q in H} tr(w_Q);
  (d) Brown: 2 - 2g - c = -mu/(6|H|) + sum (m-1)/m with g from PARI.
"""
import sys, glob, ast, json
from fractions import Fraction as Fr
from sympy import factorint, divisors
from al_lib import *

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000

eigs = {}
for fn in glob.glob('al_data/eigs_*.txt'):
    for line in open(fn):
        L, rest = line.split(' ', 1)
        eigs[int(L)] = ast.literal_eval(rest.strip())


def newtrace(L, Q):
    """trace of w_Q on S_2^new(L), Q || L."""
    ps = sorted(factorint(L))
    tot = 0
    for dim, ev in eigs[L]:
        e = 1
        for p, x in zip(ps, ev):
            if Q % p == 0:
                e *= x
        tot += dim * e
    return tot


def trace(N, Q):
    tot = 0
    for L in divisors(N):
        if L not in eigs:
            raise KeyError(L)
        if not eigs[L]:
            continue
        QL = 1
        for p, k in factorint(L).items():
            if Q % p == 0:
                QL *= p ** k
        c = 1
        for p, a in factorint(N // L).items():
            if Q % p == 0:
                c *= 1 if a % 2 == 0 else 0
            else:
                c *= a + 1
        if c:
            tot += c * newtrace(L, QL)
    return tot


def main():
    bad = 0
    nsub = 0
    nel = 0
    rows = {}
    for N in range(1, NMAX + 1):
        if any(L not in eigs for L in divisors(N)):
            continue
        tr = {Q: trace(N, Q) for Q in exact_divisors(N)}
        if tr[1] != g0(N):
            print('dim mismatch', N, tr[1], g0(N)); bad += 1
        for Q in exact_divisors(N):
            if Q == 1:
                continue
            nel += 1
            nu, fc = nu_total(N, Q)
            if nu != 2 - 2 * tr[Q]:
                print('Lefschetz mismatch', N, Q, nu, 2 - 2 * tr[Q], nu_cm(N, Q), fc); bad += 1
        for H in al_subgroups(N):
            nsub += 1
            s = signature(N, H)
            gp = Fr(sum(tr[Q] for Q in H), len(H))
            if gp != s['g']:
                print('genus mismatch', N, sorted(H), s['g'], gp); bad += 1
            lhs = 2 - 2 * gp - s['c']
            rhs = -s['mu'] / 6 + sum(Fr(m - 1, m) * v for m, v in s['ell'].items())
            if lhs != rhs:
                print('Brown mismatch', N, sorted(H)); bad += 1
            rows.setdefault(N, []).append((sorted(H), s['g'], s['c'], s['ell']))
    print(f'N <= {NMAX}: {nel} Atkin-Lehner involutions, {nsub} subgroups, mismatches: {bad}')
    json.dump({str(k): v for k, v in rows.items()}, open(f'al_data/signatures_{NMAX}.json', 'w'))


if __name__ == '__main__':
    main()
