# Exact assembly of the Theorem 4 threshold (base G(37), pools on (37,1e7], structured certificates on
# (1e7,1e9], window-sum tail on (1e9,1e11], analytic tail beyond 1e11).  All inputs are exact integers
# D (bound = D/2^96) printed by the C programs / omega2_rig_poolcheck.py, or exact rationals.
# usage: python3 omega2_rig_threshold4.py POOLS_D STRUCT_D BAL_TOTAL_1e7_1e11_D BAL_PARTIAL_1e7_1e9_D EH_1e9_1e11_D
import sys, subprocess
from fractions import Fraction
from math import prod
from sympy import primerange
Q = prod(primerange(2, 38)); gam = Fraction(212, Q)
pools, struct_, baltot, bal9, eh = (Fraction(int(x), 2**96) for x in sys.argv[1:6])
out = subprocess.run([sys.executable, "omega2_rig_analytic.py", str(10**11)], capture_output=True, text=True).stdout
an = {l.split()[0]: Fraction(l.split()[1]) for l in out.splitlines() if l.startswith("ANALYTIC")}
bal = baltot - bal9
A = gam + pools + struct_ + bal + an["ANALYTIC_Bal_D10_0.99"]
B = gam + pools + struct_ + eh + an["ANALYTIC_DdSH_D10_0.99"]
for name, v in [("gamma_G(37) = 212/P_37", gam), ("pools (37,1e7]", pools), ("structured (1e7,1e9]", struct_),
                ("Balandraud windows (1e9,1e11]", bal), ("Balandraud analytic > 1e11", an["ANALYTIC_Bal_D10_0.99"]),
                ("DdS-H windows (1e9,1e11]", eh), ("DdS-H analytic > 1e11", an["ANALYTIC_DdSH_D10_0.99"])]:
    print(f"  {name:34s} {float(v):.6e}")
print(f"ell_inf (Balandraud tail) <= {float(A):.6e}   < 5e-6: {A < Fraction(5, 10**6)}")
print(f"ell_inf (DdS-H tail only) <= {float(B):.6e}   < 7e-6: {B < Fraction(7, 10**6)}")
