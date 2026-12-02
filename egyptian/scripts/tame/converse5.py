# converse5.py -- constructive check of the proof of the converse of Theorem A (README section 2026-12-01, "Converse proved").
# Given (e, d) and the fraction F (as {denominator: multiplicity}), reconstruct delta -> G(delta) by the algorithm of the proof:
#   odd q | e (q^a || e):  m_q = floor(1/(1-P_q)),  P_q = #{x : q^a | |x^G|}/n
#                          k_q from v_q of N_{>=q}, N_{>q}   (N_pi = #{x : |x^G| coprime to pi}, pi upward closed)
#   q = 2:                 c_2 = N_{all} / prod_{odd p} c_p  gives the sign type (and k if r = 1 mod 4);
#                          if r = 3 mod 4, k from N_2 = 2 e_{2'} sum_{i in 2^k Z/d} h(i)  (h known from the odd types)
# and compare with the true G.   Usage: python3 converse5.py N [e0 e1]
import sys
from math import gcd, floor
from fractions import Fraction
from sympy import factorint, divisors, totient
from converse4 import Gfuncs, fraction, local_val, vq

def reconstruct(e, d, F):
    n = e * d
    sizes = [(n // D, mult * (n // D)) for D, mult in F]      # (class size, number of elements)
    fe = factorint(e)
    primes = sorted(fe)
    def Npi(pi):
        return sum(el for c, el in sizes if all(c % p for p in pi))
    types = {}
    dcop = d                                                  # part of d coprime to e
    for p in primes:
        while dcop % p == 0: dcop //= p
    for q in primes:
        if q == 2: continue
        a = fe[q]
        P = Fraction(sum(el for c, el in sizes if c % q**a == 0), n)
        m = floor(1 / (1 - P))
        hi = [p for p in primes if p > q]
        x = a + vq(d, q) - vq(Npi(hi), q)
        y = vq(Npi([q] + hi), q) - vq(d, q)
        ks = [k for k in range(a) if k + max(k, x) == a - y]
        assert len(ks) == 1, (e, d, q, ks)
        types[q] = ('odd', q, a, m, ks[0])
    if 2 in fe:
        a = fe[2]
        if a == 1:
            types[2] = ('2one',)
        else:
            Call = Npi(primes)
            for q, t in types.items():
                _, _, aq, m, k = t
                if dcop % m == 0: Call //= q ** (aq - k)
            if Call >= 4:
                k = a - (Call.bit_length() - 1)
                types[2] = ('2plus', a, k)
            else:
                assert Call == 2
                # h(i) = prod over odd p with m_p even, m_p | i of 1/G_p(i)
                def h(i):
                    v = Fraction(1)
                    for q, t in types.items():
                        if t[3] % 2 == 0 and i % t[3] == 0: v /= local_val(t, i)
                    return v
                e2p = e // 2**a
                N2 = Npi([2])
                cands = [k for k in range(1, max(2, a - 1)) if d % 2**k == 0
                         and 2 * e2p * sum(h(gcd(i, d) if i else d) for i in range(0, d, 2**k)) == N2]
                assert len(cands) == 1, (e, d, cands)
                types[2] = ('2minus', a, cands[0])
    G = []
    for delta in divisors(d):
        g = 1
        for t in types.values(): g *= local_val(t, delta)
        G.append(g)
    return tuple(G)

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**4
    e0 = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    e1 = int(sys.argv[3]) if len(sys.argv) > 3 else N
    tot = bad = shared = shared2 = 0
    for e in range(e0, e1 + 1):
        fe = factorint(e)
        for d, G in Gfuncs(e, N):
            F = fraction(e, d, G)
            tot += 1
            if any(d % q == 0 for q in fe): shared += 1
            if e % 2 == 0 and d % 2 == 0: shared2 += 1
            try:
                ok = reconstruct(e, d, F) == G
            except AssertionError as err:
                ok = False; print("assert", err)
            if not ok:
                bad += 1
                if bad < 10: print("FAIL", e, d, G)
    print("N=%d e in [%d,%d]: cases %d (gcd(e,d)>1: %d, 2|gcd: %d), reconstruction failures: %d" % (N, e0, e1, tot, shared, shared2, bad))
