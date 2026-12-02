"""Direct enumeration of Gamma0(N)-conjugacy classes of elliptic elements of
Delta_n(N) = {g in M2(Z): det g = n, N | c, gcd(a,N)=1}, trace t, t^2 < 4n, weighted 1/|Z_{Gamma0(N)}(g)|
(centralizer in Gamma0(N) incl. -1).  Compare with W(t) = sum_f h_w((t^2-4n)/f^2) mu(t,f,n;N) (Cohen).
g = [[a,b],[c,d]] <-> binary form Q = [c, d-a, -b] of disc t^2-4n (conjugation <-> SL2 action on forms);
Z_{SL2Z}(g) = Aut_{SL2}(Q).  Gamma0(N)-classes inside one SL2Z-class <-> cosets g Gamma0(N) <-> P^1(Z/N)."""
from hecke_lib import *
from math import gcd

def reduced_forms(D):
    """all (incl. imprimitive) reduced positive definite forms of disc D<0, with |Aut_SL2|"""
    out = []; a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a): continue
            c = (b * b - D) // (4 * a)
            if c < a or (c == a and b < 0): continue
            w = 2
            if a == c and b == 0: w = 4
            if a == b == c: w = 6
            out.append(((a, b, c), w))
        a += 1
    return out

def P1(N):
    pts = set(); out = []
    for al in range(N):
        for ga in range(N):
            if gcd(gcd(al, ga), N) != 1: continue
            key = min(((l * al) % N, (l * ga) % N) for l in range(1, N + 1) if gcd(l, N) == 1)
            if key in pts: continue
            pts.add(key); out.append(key)
    return out if N > 1 else [(1, 0)]

def complete(al, ga, N):
    # lift (al:ga) to coprime integers, find be, de with al*de - be*ga = 1
    if N == 1: return 1, 0, 0, 1
    while gcd(al, ga) != 1:
        al += N
    from sympy import gcdex
    x, y, g = gcdex(al, ga)  # x*al + y*ga = 1
    return al, -int(y), ga, int(x)

def W_direct(t, n, N, P1N):
    D = t * t - 4 * n; s = F(0)
    for (a0, b0, c0), w in reduced_forms(D):
        for sgn in (1, -1):
            A, B, C = sgn * a0, sgn * b0, sgn * c0
            cnt = 0
            for (al, ga) in P1N:
                al, be, ga, de = complete(al, ga, N)
                A2_ = A * al * al + B * al * ga + C * ga * ga
                B2_ = 2 * A * al * be + B * (al * de + be * ga) + 2 * C * ga * de
                if A2_ % N: continue
                if (t - B2_) % 2: continue
                a = (t - B2_) // 2
                if gcd(a, N) == 1: cnt += 1
            s += F(cnt, w)
    return s

bad = cnt = 0
for N in range(1, 51):
    P1N = P1(N)
    for n in range(1, 31):
        tmax = isqrt(4 * n - 1)
        for t in range(-tmax, tmax + 1):
            if (t * t - 4 * n) % 4 not in (0, 1): continue
            wd, wc = W_direct(t, n, N, P1N), elliptic_weight(t, n, N); cnt += 1
            if wd != wc:
                bad += 1
                if bad < 20: print("MISMATCH N,n,t", N, n, t, wd, wc)
print(f"direct Gamma0(N)-class count vs Cohen W(t): {cnt} cases (N<=50, n<=30, all t^2<4n), {bad} mismatches")
for N, n in [(11, 1), (11, 2), (11, 3), (12, 5), (23, 2)]:
    P1N = P1(N)
    print(N, n, {t: str(W_direct(t, n, N, P1N)) for t in range(-isqrt(4*n-1), isqrt(4*n-1)+1)})
