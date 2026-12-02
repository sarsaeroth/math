#!/usr/bin/env python3
"""Z^{p-1} x| C_p (C_p acting on Z[zeta_p] by the companion matrix of Phi_p): fixed-point-free
point group, so deficit = 1/|H| = 1/p.  Predicted atoms: p(p-1) classes with c = p^2.
Also C_{2p} = <-zeta_p> (also fixed-point-free). Finite quotients only for m^n <= 2e5 (memory)."""
import numpy as np
from fractions import Fraction as Fr
from collections import Counter
from cryst_verify import SG, predict, fast, brute, fmt_ms

def rec(name, C):
    n = C.shape[0]; H = [np.eye(n, dtype=np.int64)]
    while True:
        X = H[-1] @ C
        if (X == np.eye(n, dtype=np.int64)).all(): break
        H.append(X)
    return {"name": name, "number": 0, "dim": n, "H": [h.tolist() for h in H], "t": [[[0, 1]] * n for _ in H]}

for p in (3, 5, 7):
    n = p - 1
    C = np.zeros((n, n), dtype=np.int64)
    for i in range(1, n): C[i, i - 1] = 1
    C[:, n - 1] = -1  # companion of 1+x+...+x^{p-1}
    for name, M in ((f"C{p}", C), (f"C{2*p}", -C)):
        G = SG(rec(name, M))
        P = predict(G)
        at = Counter(c for c, *_ in P); s = sum((Fr(1, c) for c in at.elements()), Fr(0))
        chk = []
        ms_ = [m for m in range(1, 2 * p + 1) if m ** n <= 2 * 10**5]
        for m in ms_:
            Fm = fast(G, m)
            good = Counter(int(1 / t) for t, _, d in Fm if d != 0)
            if G.N * m ** n <= 3 * 10**5:
                B = brute(G, m)
                assert Counter((t, d != 0) for t, _, d in B) == Counter((t, d != 0) for t, _, d in Fm)
            chk.append(good == at)
        print(f"n={n} H={name} |H|={G.N} atoms: {fmt_ms(at)}  sigma={s} deficit={1-s}  stable at m: {[m for m,c in zip(ms_, chk) if c]} (tested m <= {ms_[-1]})")
