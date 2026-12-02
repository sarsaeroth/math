# sph_lb_exact_check.py CERT [solution_file] -- independent checker for a sph_lb_exact certificate.
# Pure Python (no numpy / sympy): own prime sieve, own exact arithmetic, a different ("push", None = unreachable) DP.
# Checks:
#  (a) the side conditions of Lemma 2: q1 < q2 the two smallest primes > s0 satisfy 2*q1*q2 > lam (every term with
#      >= 2 primes > s0 exceeds lam), and s0 is a prime;
#  (b) the certificate lists exactly the primes r with s0 < r and 6r < lam (larger r have only w <= 0 items);
#  (c) every listed U_r, Z_r, pen_r, bound_r and Wsmall equals an independent exact recomputation;
#  (d) W = Wsmall + sum bound_r and kbound = lam - W, and prints ceil(kbound) = certified lower bound for k.
#  (e) optional sanity check on a solution file: Lemma 1 congruences hold for every prime, and sum_S w = lam - k <= W.
import sys
from fractions import Fraction
from multiprocessing import Pool


def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def load(fn):
    head = {}; rows = []
    for line in open(fn):
        if line.startswith("#") or not line.strip(): continue
        t = line.split()
        if len(t) == 2: head[t[0]] = t[1]
        else: rows.append((int(t[0]),) + tuple(Fraction(x) for x in t[1:]))
    return head, rows


def recompute(args):
    lam, smallp, q, r = args
    pairs = [(smallp[i], smallp[j]) for i in range(len(smallp)) for j in range(i + 1, len(smallp))]
    den = r
    for p in smallp: den *= p
    U = 0
    dp = [None] * r; dp[0] = 0                     # dp[x] = best den*sum w over subsets with sum (ab)^{-1} == x mod r
    for a, b in pairs:
        n = a * b * r
        v = lam * den // n - den                   # exact: n | den
        assert v * n == lam * den - den * n
        if v > 0: U += v
        inv = pow(a * b, r - 2, r)                 # Fermat inverse
        new = dp[:]
        for x in range(r):
            d = dp[x]
            if d is not None:
                y = x + inv
                if y >= r: y -= r
                c = d + v
                if new[y] is None or c > new[y]: new[y] = c
        dp = new
    Z = Fraction(max(dp[0], 0), den)
    others = [x for x in q if x != r][:2]
    o1, o2 = others
    pen2 = Fraction(2 * r * o1 - lam, 2 * r * o1) / 2      # helper c*r*o with one other large prime o >= o1, c >= 2
    pen3 = Fraction(r * o1 * o2 - lam, r * o1 * o2) / 3    # helper r*o*o' with o < o' large, o >= o1, o' >= o2
    pen = min(pen2, pen3)
    assert pen > 0
    Uf = Fraction(U, den)
    return r, Uf, Z, pen, max(Z, Uf - pen)


def main():
    head, rows = load(sys.argv[1])
    lam = int(head["lam"]); s0 = int(head["s0"])
    pr = primes_upto(lam)
    prset = set(pr)
    assert s0 in prset
    q = [p for p in pr if p > s0][:3]
    assert 2 * q[0] * q[1] > lam, "helpers not all > lam"                            # (a)
    smallp = [p for p in pr if p <= s0]
    large = [p for p in pr if s0 < p and 6 * p < lam]
    assert [row[0] for row in rows] == large, "prime list mismatch"                   # (b)
    Ws = Fraction(0)
    for i in range(len(smallp)):
        for j in range(i + 1, len(smallp)):
            for l in range(j + 1, len(smallp)):
                n = smallp[i] * smallp[j] * smallp[l]
                if n < lam: Ws += Fraction(lam, n) - 1
    assert Ws == Fraction(head["Wsmall"]), "Wsmall mismatch"                         # (c)
    with Pool(3) as pool:
        mine = pool.map(recompute, [(lam, smallp, q, r) for r in large], chunksize=2)
    bad = [r for r, m in zip(rows, mine) if tuple(r) != tuple(m)]
    assert not bad, "row mismatch at r = %s" % [b[0] for b in bad[:5]]               # (c)
    W = Ws + sum(m[4] for m in mine)
    assert W == Fraction(head["W"]) and lam - W == Fraction(head["kbound"])           # (d)
    kb = lam - W
    kcert = -((-kb.numerator) // kb.denominator)
    print("certificate OK: lam = %d, s0 = %d, %d large primes, lam - W ~ %.9f (exact rational, %d-digit denominator), so k >= %d"
          % (lam, s0, len(large), kb.numerator / kb.denominator, len(str(kb.denominator)), kcert))
    if len(sys.argv) > 2:                                                              # (e)
        xs = [int(l) for l in open(sys.argv[2]) if l.strip()]
        assert len(set(xs)) == len(xs)
        assert sum(Fraction(1, x) for x in xs) == 1
        allp = primes_upto(max(xs) // 6)
        for p in allp:
            t = sum(pow(x // p, p - 2, p) for x in xs if x % p == 0) % p
            assert t == 0, "Lemma 1 fails at %d" % p
        sw = sum(Fraction(lam, x) - 1 for x in xs)
        assert sw == lam - len(xs) and sw <= W
        print("solution %s: %d terms, Lemma 1 congruences hold for all primes, sum w = lam - k <= W: ok"
              % (sys.argv[2], len(xs)))


if __name__ == "__main__":
    main()
