"""Direction 3 experiment: Hankel determinants for a gamma-valued discrete functional.
gamma = regularised zeta(1).  L_n(P) := reg sum_{t>=1} R_n(t) P(t),  R_n(t) = n!^s / (t)_{n+1}^s,
regularised by Hurwitz/zeta constant terms:  reg sum_{t>=1} 1/(t+k) = gamma - H_k,
reg sum_{t>=1} 1/(t+k)^i = zeta(i) - H_k^{(i)} (i>=2),  reg sum_{t>=1} t^j = zeta(-j).
Values lie in Q + Q gamma + sum_i Q zeta(i).  For s=1 only gamma appears (and zeta(-j) rationals).
Delta_{n,m} = det(L_n(t^{i+j}))_{i,j<m} is a polynomial in gamma of degree <= m.
We report log10|Delta| and log10 of its exact denominator (as a polynomial in gamma, i.e. the
denominator it would have if gamma were an integer), the FLSZ-style test quantity."""
from fractions import Fraction as Fr
from math import factorial, comb, log10, lcm
import sympy as sp, mpmath as mp, sys
mp.mp.dps = 300
G = +mp.euler
def Hk(k): return sum(Fr(1, i) for i in range(1, k+1))
def zeta_neg(j): return Fr(sp.Rational(sp.zeta(-j)).p, sp.Rational(sp.zeta(-j)).q)
def moment(n, j):
    """L_n(t^j) for s=1 as (rational part, gamma coefficient)."""
    # partial fractions of n! t^j /(t)_{n+1}: residue at t=-k: n!(-k)^j * (-1)^k/(k!(n-k)!) = (-1)^k C(n,k) (-k)^j
    res = [Fr((-1)**k*comb(n, k)*(-k)**j) for k in range(n+1)]
    # polynomial part q(t) = (n! t^j - sum_k res_k * prod_{l!=k}(t+l)) / (t)_{n+1}  -> compute via sympy
    t = sp.symbols('t')
    if j >= n+1:
        num = sp.factorial(n)*t**j
        den = sp.prod([t+l for l in range(n+1)])
        q, r = sp.div(sp.Poly(num, t), sp.Poly(den, t))
        qc = q.all_coeffs()[::-1]
    else:
        qc = []
    rat = sum((-r_)*Hk(k) for k, r_ in enumerate(res))      # residue part: sum a_k (gamma - H_k)
    gam = sum(res)
    for i, c in enumerate(qc):
        c = Fr(int(sp.Rational(c).p), int(sp.Rational(c).q))
        rat += c*zeta_neg(i)
    return rat, gam
def det_frac(M):
    M = [row[:] for row in M]; n = len(M); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c+1, n):
            f = M[r][c]/M[c][c]
            if f: M[r] = [M[r][k]-f*M[c][k] for k in range(n)]
    return d
def hankel_poly(n, m):
    mom = [moment(n, j) for j in range(2*m-1)]
    pts = list(range(m+1)); vals = []
    for g in pts:
        M = [[mom[i+j][0] + g*mom[i+j][1] for j in range(m)] for i in range(m)]
        vals.append(det_frac(M))
    # Lagrange interpolation -> coefficients in gamma
    x = sp.symbols('x')
    poly = sp.interpolate(list(zip(pts, [sp.Rational(v.numerator, v.denominator) for v in vals])), x)
    return sp.Poly(poly, x), mom
if __name__ == "__main__":
    for n in [int(a) for a in sys.argv[1:]] or [4, 8, 12]:
        for m in range(n//2 + 1, n//2 + 9):
            P, mom = hankel_poly(n, m)
            coeffs = P.all_coeffs()
            den = 1
            for c in coeffs: den = lcm(den, int(sp.Rational(c).q))
            val = sum(mp.mpf(int(sp.Rational(c).p))/int(sp.Rational(c).q)*G**(len(coeffs)-1-i) for i, c in enumerate(coeffs))
            gdeg = P.degree()
            print(f"n={n:3d} m={m:3d} deg_gamma={gdeg:3d} log10|Delta|={float(mp.log10(abs(val))) if val!=0 else float('-inf'):9.2f} log10 den={log10(den):8.2f} test=log10(|Delta|*den)={float(mp.log10(abs(val)))+log10(den) if val!=0 else float('-inf'):9.2f}", flush=True)
