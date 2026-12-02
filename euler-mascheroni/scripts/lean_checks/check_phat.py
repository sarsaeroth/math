"""Check the closed forms for Phat, Qhat used in WIP/RivoalForms.lean (exact rationals)."""
from fractions import Fraction as F
from math import comb, factorial, prod
for n in range(0, 9):
    for m in range(0, 30):
        P = sum(F((-1)**j * comb(n, j) * comb(n + j, j), m + j + 1) for j in range(n + 1))
        Q = sum(F((-1)**k * comb(n, k) * comb(2*n + k, n), m + k + 1) for k in range(n + 1))
        Fm = F(factorial(m), factorial(m + n + 1))
        Pf = (-1)**n * prod(m - i for i in range(n)) * Fm
        Qf = (-1)**n * prod(m - n - i for i in range(n)) * Fm
        assert P == Pf, (n, m, P, Pf)
        assert Q == Qf, (n, m, Q, Qf)
print("Phat/Qhat closed forms verified exactly for n<=8, m<30")
