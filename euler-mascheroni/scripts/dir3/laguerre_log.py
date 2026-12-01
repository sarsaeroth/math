"""Continuous functional L(P) = int_0^inf P(x) e^{-x} log x dx = sum p_k k!(H_k - gamma).
Normalised Hankel det in the integer-valued basis x^i/i!:  D_m = det[C(i+j,i)(H_{i+j}-gamma)],
whose denominator divides prod_i d_{i+m} (times b^m if gamma=a/b).  Since det[C(i+j,i)] = 1,
D_m = prod of eigenvalues of the compression of log x to polys of degree < m in L^2(e^{-x})."""
import mpmath as mp
from math import comb, log10, lcm
mp.mp.dps = 200
G = +mp.euler
H = [mp.mpf(0)]
for k in range(1, 400): H.append(H[-1] + mp.mpf(1)/k)
for m in (5, 10, 20, 40, 60, 80):
    A = mp.matrix(m, m)
    for i in range(m):
        for j in range(m): A[i, j] = comb(i+j, i)*(H[i+j] - G)
    B = mp.matrix(m, m)
    for i in range(m):
        for j in range(m): B[i, j] = comb(i+j, i)
    D = mp.det(A)
    # denominator bound: row i entries have denominators | d_{i+m-1}
    den = 1; dd = 1
    for i in range(m):
        d = 1
        for k in range(1, i+m): d = lcm(d, k)
        den *= d
    ev = mp.eig(mp.inverse(B)*A, left=False, right=False)
    ev = sorted([mp.re(e) for e in ev])
    print(f"m={m:3d} log10|D_m|={float(mp.log10(abs(D))):8.2f}  log10(den bound)={log10(den):9.1f}  need log10|D|<{-log10(den):9.1f}  eig range [{float(ev[0]):.2f},{float(ev[-1]):.2f}]  (log of Laguerre-zero range [{float(mp.log(mp.mpf(1)/(4*m))):.2f},{float(mp.log(4*m)):.2f}])")
