"""Analysis: genus-0 lists, supersingular primes, asymptotics of the torsion part.
Uses al_lib (class-number fixed-point formula, verified against PARI for N <= 1000 by al_verify.py).
Usage: python3 al_analysis.py NMAX_STATS
"""
import sys, math
from fractions import Fraction as Fr
from sympy import primerange, factorint
import al_lib
from al_lib import *

NST = int(sys.argv[1]) if len(sys.argv) > 1 else 5000

# fast class numbers by sieving reduced forms (replaces the slow per-D enumeration)
def class_number_table(X):
    h = [0] * (X + 1)  # h[-D]
    a = 1
    while 3 * a * a <= X:
        for b in range(-a + 1, a + 1):
            c = a
            while True:
                if c == a and b < 0:
                    c += 1
                    continue
                D = 4 * a * c - b * b
                if D > X:
                    break
                if math.gcd(math.gcd(a, abs(b)), c) == 1:
                    h[D] += 1
                c += 1
        a += 1
    return h

HT = class_number_table(4 * max(NST, 2000) + 4)
al_lib.h_form = lambda D: HT[-D]


def full(N):
    return frozenset(exact_divisors(N))


def torsion(sig):
    return sum(Fr(m - 1, m) * v for m, v in sig['ell'].items())


print('== Genus-0 lists (N <= 1000) ==')
g0plus, g0fricke = [], []
for N in range(1, 1001):
    s = signature(N, full(N))
    if s['g'] == 0:
        g0plus.append(N)
    if N > 1 and signature(N, frozenset({1, N}))['g'] == 0:
        g0fricke.append(N)
print('X0(N)/W (all AL) genus 0:', len(g0plus), g0plus)
print('X0(N)/w_N (Fricke) genus 0 (N>1):', len(g0fricke), g0fricke)

print('\n== Primes: X0(p)+ ==')
lst = []
for p in primerange(2, 2000):
    s = signature(p, frozenset({1, p}))
    if s['g'] == 0:
        lst.append(p)
print('p < 2000 with g(X0(p)+) = 0:', lst)
# Ogg's genus formula g+ = (n - s)/2, n = g0+1, s = nu(w_p)/2 ; compare with supersingular data
try:
    ss = {}
    for line in open('al_data/supersingular_2000.txt'):
        p, n, s_, sd, h4, h1 = map(int, line.split())
        ss[p] = (n, s_, sd, h4, h1)
    bad = 0
    for p, (n, s_, sd, h4, h1) in ss.items():
        nu, fc = nu_total(p, p)
        gplus = signature(p, frozenset({1, p}))['g']
        ok = (n == g0(p) + 1 and s_ == sd and 2 * s_ == nu - fc
              and HT[4 * p] == h4 and (h1 == 0 or HT[p] == h1)
              and gplus * 2 == n - s_)
        # Deuring/Gross class-number count of F_p-rational supersingular j
        if p % 4 == 1:
            pred = h4 // 2
        elif p % 8 == 7:
            pred = h1
        else:
            pred = 2 * h1
        ok = ok and pred == s_
        # mass formula count n = (p-1)/12 + (1-(-4/p))/4 + (1-(-3/p))/3
        l4 = 1 if p % 4 == 1 else -1
        l3 = 1 if p % 3 == 1 else -1
        ok = ok and Fr(p - 1, 12) + Fr(1 - l4, 4) + Fr(1 - l3, 3) == n
        if not ok:
            bad += 1
            print('supersingular mismatch', p, n, s_, sd, nu, fc, gplus)
    print(f'supersingular checks for {len(ss)} primes 5 <= p < 2000: mismatches {bad}')
    print('primes with s = n (all ss j in F_p):', [p for p, v in ss.items() if v[0] == v[1]])
except FileNotFoundError:
    print('(no supersingular data yet)')

print(f'\n== Asymptotics, N <= {NST} ==')
import statistics
ratios_full, ratios_fr, expo = [], [], []
buckets = {}
for N in range(2, NST + 1):
    sf = signature(N, full(N))
    w = len(exact_divisors(N))
    mu = mu0(N)
    T = torsion(sf)
    ratios_full.append(float(T / (Fr(mu, 6 * w))))
    nuN, fc = nu_total(N, N)
    ratios_fr.append(nuN / mu)
    if N > 100:
        expo.append(math.log(max(nuN, 1)) / math.log(N))
    x = float(Fr(12 * w * sf['g'], mu))
    buckets.setdefault(len(factorint(N)), []).append(x)
print('torsion/|chi| for Gamma0(N)+ : mean %.4f, max %.4f (N>100: max %.4f)' % (
    statistics.mean(ratios_full), max(ratios_full), max(ratios_full[99:])))
print('nu(w_N)/mu : mean %.4f ; mean log nu(w_N)/log N (N>100) = %.4f, min %.3f max %.3f' % (
    statistics.mean(ratios_fr), statistics.mean(expo), min(expo), max(expo)))
for k in sorted(buckets):
    v = buckets[k]
    print('omega=%d: count %5d, 12*2^omega*g+/mu mean %.4f min %.4f max %.4f' % (
        k, len(v), statistics.mean(v), min(v), max(v)))
# windows
for lo, hi in [(2, 1000), (1000, 2000), (NST // 2, NST)]:
    v = [float(Fr(12 * len(exact_divisors(N)) * signature(N, full(N))['g'], mu0(N))) for N in range(max(lo, 2), hi + 1)]
    print('N in [%d,%d]: mean of 12|W| g+/mu = %.4f' % (lo, hi, statistics.mean(v)))
