# Independent random-sample re-check of the BEG windows on (1e5, 1e7]:
# for random primes p, rebuild the window greedily with numpy (boolean array + np.roll, a third
# implementation besides the Python big-int and C bitsets), and compare the window size k_p and lowest
# prime with omega2_rig_window (run on the single prime p with -v).  Also checks that the window
# just below the C window (k_p - 1 primes) does NOT cover (so the C window is the minimal prefix).
# usage: python3 omega2_rig_sample.py NSAMPLE SEED RIGWIN_BINARY
import sys, random, subprocess
import numpy as np
from sympy import prevprime, randprime

N = int(sys.argv[1]); random.seed(int(sys.argv[2])); BIN = sys.argv[3]
bad = 0
for it in range(N):
    p = randprime(10**5 + 1, 10**7)
    out = subprocess.run([BIN, str(p - 1), str(p), "-", "-v"], capture_output=True, text=True).stdout.split("\n")[0]
    pc, kc, lowc, _ = map(int, out.split())
    assert pc == p
    S = np.zeros(p, dtype=bool); S[0] = True; s = p; k = 0; prev_full = None
    while not S.all():
        s = prevprime(s); r = pow(s, -1, p); k += 1
        S = S | np.roll(S, r)
    ok = (k == kc and s == lowc)
    bad += not ok
    print(f"p={p}: numpy k={k} low={s} | C k={kc} low={lowc} {'OK' if ok else 'MISMATCH'}", flush=True)
print(f"{N} samples, {bad} mismatches")
