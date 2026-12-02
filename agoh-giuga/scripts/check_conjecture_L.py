"""Tests for the specific lemmas stated in the preprint (Lemma 7.1 and Section 10) (no asymptotic numerics).

T1  Gap-roughness lemma: for squarefree n and consecutive divisors u < v of n,
      every prime p | n with p not dividing u satisfies p >= v/u, and P^-(v) >= v/u.
    Checked exhaustively for all consecutive pairs of all squarefree n <= 2*10^4,
    and of the 12 known weak Giuga numbers.
T2  Lemma S (balanced divisor): for each known weak Giuga n, every x in {n, ..., 2n-1}
    sampled at the endpoints x = n and x = 2n-1, with C = max(2, omega(n)) and t = sqrt(x/C),
    there is e | n with t/2 < e <= C t and omega(e) >= omega(n)/2.
T3  Consequence used in Theorem B: for each known weak Giuga n and several t in [2, sqrt n],
    the least divisor d* >= t satisfies P^-(d*) > d*/t, and d* <= omega(n) * t.
T4  Lattice example (Prop 4.3): n = a * p1 * p2 * p3 with a = 2*3*29*31*37*41*43*47*53 and
    p_{l+1} the largest prime below (a p1...pl)/2. Check (i) n is archimedean-admissible
    (prefix inequalities of the preprint, Lemma 10.2, exact rationals); (ii) the only prefix
    jump q_{i+1}/a_i > 4 is at i = 2 (29/6); (iii) D(n) has a consecutive-divisor gap of
    ratio 29/6 at every scale 6 * P for P a divisor of p1 p2 p3 (the translated gaps).
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
from sympy import factorint, prevprime, primerange

A007850 = [30, 858, 1722, 66198, 2214408306, 24423128562, 432749205173838,
           14737133470010574, 550843391309130318,
           244197000982499715087866346, 554079914617070801288578559178,
           1910667181420507984555759916338506]


def divisors_from_primes(ps):
    ds = [1]
    for p in ps:
        ds += [d * p for d in ds]
    return sorted(ds)


def check_gap_roughness(ps):
    ds = divisors_from_primes(ps)
    for u, v in zip(ds, ds[1:]):
        rho = Fraction(v, u)
        for p in ps:
            if u % p != 0:
                assert p >= rho, (ps, u, v, p)
        if v > 1:
            pmin = min(p for p in ps if v % p == 0)
            assert pmin >= rho, (ps, u, v)


# ---------------- T1
cnt = 0
for n in range(2, 20001):
    f = factorint(n)
    if any(e > 1 for e in f.values()):
        continue
    check_gap_roughness(sorted(f))
    cnt += 1
for n in A007850:
    check_gap_roughness(sorted(factorint(n)))
print("T1 gap-roughness: OK on", cnt, "squarefree n <= 2e4 and the 12 known terms")

# ---------------- T2
for n in A007850:
    ps = sorted(factorint(n))
    r = len(ps)
    C = max(2, r)
    ds = divisors_from_primes(ps)
    for x in (n, 2 * n - 1):
        t2 = Fraction(x, C)  # t^2
        ok = False
        for e in ds:
            # t/2 < e <= C t  <=>  e^2 > t^2/4 and e^2 <= C^2 t^2
            if 4 * e * e > t2 and e * e <= C * C * t2:
                if 2 * sum(1 for p in ps if e % p == 0) >= r:
                    ok = True
                    break
        assert ok, (n, x)
print("T2 balanced divisor (Lemma S): OK on 12 known terms")

# ---------------- T3
for n in A007850:
    ps = sorted(factorint(n))
    r = len(ps)
    ds = divisors_from_primes(ps)
    for t in sorted({2, 3, 10, 100, isqrt(isqrt(n)) + 1, isqrt(n) // 7 + 1, isqrt(n)}):
        if t < 2 or t > isqrt(n):
            continue
        dstar = min(d for d in ds if d >= t)
        pmin = min(p for p in ps if dstar % p == 0)
        assert pmin * t > dstar, (n, t, dstar)
        assert dstar <= r * t, (n, t, dstar)
print("T3 least divisor >= t is rough and <= omega*t: OK")

# ---------------- T4
a_primes = [2, 3, 29, 31, 37, 41, 43, 47, 53]
a = prod(a_primes)
chain = []
cur = a
for _ in range(3):
    p = prevprime(cur // 2)
    chain.append(p)
    cur *= p
ps = sorted(a_primes + chain)
n = prod(ps)
# (i) AA via prefix inequalities sigma(b_i) >= 1/a_i + 1/n, 0 <= i < r
for i in range(len(ps)):
    ai = prod(ps[:i])
    tail = sum(Fraction(1, p) for p in ps[i:])
    assert tail >= Fraction(1, ai) + Fraction(1, n), ("AA fails", i)
# (ii) jumps
jumps = [(i, Fraction(ps[i], prod(ps[:i]))) for i in range(len(ps))
         if ps[i] > 4 * prod(ps[:i])]
assert [i for i, _ in jumps] == [2], jumps
# (iii) translated gaps
ds = divisors_from_primes(ps)
dset = set(ds)
for k in range(len(chain) + 1):
    for S in combinations(chain, k):
        P = prod(S)
        lo, hi = 6 * P, 29 * P
        inside = [d for d in ds if lo < d < hi]
        assert not inside, (S, inside[:3])
        assert lo in dset and hi in dset
print("T4 lattice example: AA, single jump 29/6 at i=2, gaps (6P, 29P) for all 8 P: OK")
print("    n =", n, "~ 10^%d" % (len(str(n)) - 1), ", omega =", len(ps))
