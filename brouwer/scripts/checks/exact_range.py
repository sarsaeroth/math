# Exact range check for Conjecture B via the Gram bound.
# For f > t: excess <= h(f) = k t - (k-1) f + sqrt(t (f-t)(f-1)); h is concave on f >= t.
# B holds at (k,t) if  max_{f >= g+1} h(f) <= g, g = g_k(t)  (f <= g is trivial).
# Concave h: maximum over [g+1, inf) is h(g+1) if h'(g+1) <= 0, else at the stationary point
# (or +inf if sqrt(t) >= k-1).  Uses exact rational comparisons where possible.
from math import sqrt
from fractions import Fraction
from cascade import g
def hmax(k, t, f0):
    if sqrt(t) >= k - 1: return float('inf')
    # stationary point of -(k-1) f + sqrt(t) sqrt((f-c)^2 - d^2), c=(t+1)/2, d=(t-1)/2:
    # sqrt(t) x / sqrt(x^2-d^2) = k-1  =>  x^2 = (k-1)^2 d^2 / ((k-1)^2 - t)
    c = (t + 1) / 2; d = (t - 1) / 2
    xs = sqrt((k-1)**2 * d*d / ((k-1)**2 - t)) if d > 0 else 0.0
    fs = c + xs
    f = max(f0, fs)
    return k*t - (k-1)*f + sqrt(t*(f-t)*(f-1))
rows = []
for k in range(3, 41):
    T = 0
    while True:
        t = T + 1; G = g(t, k)
        if hmax(k, t, G + 1) <= G + 1e-9: T = t
        else: break
    rows.append((k, T))
print(" ".join(f"{k}:{T}" for k, T in rows))
