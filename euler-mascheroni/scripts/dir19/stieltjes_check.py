# Exact check of the finite-M identity for the Stieltjes forms (Lean file Stieltjes.lean).
# B_n S_M - A_n = sum_{k<=M} (-1)^k m_n(k) + (-1)^{M+1} rho_n(M+1),
#   m_n(k) = (-1)^n k! * k(k-1)...(k-n+1),
#   rho_0 = 0, rho_1(K) = -K!, rho_{n+2}(K) = 2(n+2) rho_{n+1}(K) - m_{n+1}(K) - (n+1)^2 rho_n(K).
from math import factorial as f
def ff(k, n):
    r = 1
    for i in range(n): r *= (k - i)
    return r
N = 14
B = [1, 2]; A = [0, 1]
for n in range(2, N + 3):
    B.append(2*n*B[n-1] - (n-1)**2*B[n-2]); A.append(2*n*A[n-1] - (n-1)**2*A[n-2])
m = lambda n, k: (-1)**n * f(k) * ff(k, n)
def rho(n, K):
    r = [0, -f(K)]
    for j in range(2, n + 1):
        r.append(2*j*r[j-1] - m(j-1, K) - (j-1)**2*r[j-2])
    return r[n]
S = lambda M: sum((-1)**k * f(k) for k in range(M + 1))
for n in range(N):
    assert B[n]*A[n+1] - B[n+1]*A[n] == f(n)**2
    for M in range(0, 3*N):
        lhs = B[n]*S(M) - A[n]
        rhs = sum((-1)**k * m(n, k) for k in range(M + 1)) + (-1)**(M+1) * rho(n, M+1)
        assert lhs == rhs, (n, M)
        assert rho(n, M+1) % f(M+1) == 0
        if M + 1 >= 2*n: assert lhs % f(n)**2 == 0
    mins = [M for M in range(3*N) if all((B[n]*S(MM) - A[n]) % f(n)**2 == 0 for MM in range(M, 3*N))]
    print(n, "smallest M from which (n!)^2 | B_n S_M - A_n holds (up to", 3*N, "):", mins[0], " bound 2n-1 =", 2*n-1)
print("all checks passed")
